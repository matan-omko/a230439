// Shared work descriptions and CUDA kernels for solver.cpp.
#include <cstddef>
#include <cstdint>
#ifdef FOREST
#include <vector>
namespace forest {
constexpr int pageBits=20, pageSize=1<<pageBits;
// Head is implicit in the slice. Keep the value and low id byte together.
struct Page {
  uint32_t word[pageSize];
  uint8_t high[pageSize];
  int id(int i)const{return (high[i]<<8)|(word[i]>>24);}
  int value(int i)const{return word[i]&0xffffff;}
};
#ifdef GPU_HEADER
#define HD
#else
#define HD __device__
#endif
struct Slice {uint32_t start;int size;};
struct View {
  uint32_t start;
  int off,last;
  HD Slice at(const int* offsets,int h)const{
    if(h>last)return {0,0};
    auto p=offsets+off+h;
    return {start+p[0],p[1]-p[0]};
  }
};
// One task per series and partner coefficient u. The X coefficients
// needed for contractions run backwards from t-u-1 down to zero.
struct Task {
  View y,subtract;
  int x,degree;
  bool seed,symmetric;
  template<class Sink>
  HD void run(Sink& out,const View* xs,const int* offsets,int k,int d)const{
    if(k<=subtract.last&&k<=d){
      auto left=subtract.at(offsets,k);
      if(left.size){
        auto right=xs[x+degree];
        for(int b=1;b<=right.last&&b+k<=d;b++)
          out.outer(k,b,left,right.at(offsets,b),true);
      }
    }
    if(!k||k>degree||y.last<0||(seed&&k!=degree))return;
    auto other=xs[x+degree-k];
    if(other.last<0)return;
    for(int flip=0;flip<(symmetric?1:2);flip++){
      View small=flip?y:other,large=flip?other:y;
      for(int h=k;h>=0;h-=k){
        auto left=small.at(offsets,h);
        if(!left.size)continue;
        // Head zero denotes all positive heads. For difference > k
        // we again obtain every positive head, followed by k.
        auto any=large.at(offsets,0);
        if(any.size)out.outer(0,k,left,any,false);
        for(int j=1;j<=d&&(j+k<=large.last||(any.size&&j<=k));j++){
          int b=k%j;
          if(any.size&&j<=k)out.outer(j-b,b,left,any,false);
          if(j+k<=large.last)out.outer(j-b,b,left,large.at(offsets,j+k),false);
        }
      }
    }
  }
};
#undef HD
struct Cell {int pos,value;};
struct Range {int start,size;};
struct Plan {
  std::vector<View> xs;
  std::vector<int> offsets;
  std::vector<Task> tasks;
};
struct Work {
  unsigned long long terms,elim,products;
  float milliseconds;
};
#if defined(GPU) || !defined(GPU_HEADER)
void upload(int page,int offset,const Page* src,int count);
Work contract(const Plan& plan,const int* minimum,int n,int t,int d,
              Range* rows,std::vector<Cell>& out);
#endif
}
#ifndef GPU_HEADER
#include <cuda_runtime.h>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
namespace forest {
using U=unsigned long long;
#define CK(expr) do{cudaError_t err=(expr);if(err!=cudaSuccess){fprintf(stderr,"CUDA error line %d: %s\n",__LINE__,cudaGetErrorString(err));abort();}}while(0)
constexpr int pages=1<<(32-pageBits);
__device__ Page* archive[pages];
void upload(int page,int offset,const Page* src,int count){
  // Keep the oldest (most reused) pages resident. Stream the excess
  // from mapped, pinned host memory, leaving room for tiles and indices.
  constexpr int resident=(7ULL<<30)/sizeof(Page);
  static Page* data[pages];
  if(!data[page]){
    Page* device;
    if(page<resident){
      CK(cudaMalloc(&data[page],sizeof(Page)));
      device=data[page];
    }else{
      CK(cudaHostAlloc(&data[page],sizeof(Page),cudaHostAllocMapped));
      CK(cudaHostGetDevicePointer(&device,data[page],0));
    }
    CK(cudaMemcpyToSymbol(archive,&device,sizeof(Page*),page*sizeof(Page*)));
  }
  if(page>=resident){
    std::copy_n(src->word+offset,count,data[page]->word+offset);
    std::copy_n(src->high+offset,count,data[page]->high+offset);
    return;
  }
  CK(cudaMemcpy(data[page]->word+offset,src->word+offset,count*sizeof(uint32_t),cudaMemcpyHostToDevice));
  CK(cudaMemcpy(data[page]->high+offset,src->high+offset,count,cudaMemcpyHostToDevice));
}
__device__ uint2 entry(const Page* page,int pos){
  uint32_t x=page->word[pos];
  return make_uint2((page->high[pos]<<8)|(x>>24),x&0xffffff);
}
// Each warp expands one contraction head or one subtraction head at a time.
// The host never constructs the individual outer products on this path.
struct Tile {
  int first,rows,width,n,d;
  const int* minimum;
  U* sums;
  Work* work;
  __device__ void trim(Slice& s,int limit)const{
    auto page=archive[s.start>>pageBits];
    int pos=s.start&(pageSize-1);
    while(s.size&&minimum[entry(page,pos+s.size-1).x]>limit)s.size--;
  }
  __device__ void outer(int a,int b,Slice x,Slice y,bool sub)const{
    int limit=d-max(a,1)-b;
    if(!y.size||limit<0||a*n>=first+rows||(a+1)*n<=first)return;
    trim(x,d);trim(y,limit);
    if(!x.size||!y.size)return;
    int lane=threadIdx.x%32;
    // A panel can straddle tiles. Count it only at its first row.
    if(!lane&&a*n>=first){
      atomicAdd(&work->products,1ULL);
      atomicAdd(sub?&work->elim:&work->terms,U(x.size)*y.size);
    }
    const auto left=archive[x.start>>pageBits],right=archive[y.start>>pageBits];
    unsigned cols=y.size;
    for(unsigned i=lane;i<x.size*cols;i+=32){
      auto l=entry(left,(x.start&(pageSize-1))+i/cols);
      unsigned row=a*n+l.x-first;
      if(row>=unsigned(rows))continue;
      auto r=entry(right,(y.start&(pageSize-1))+i%cols);
      U v=U(l.y)*r.y;
      // One contribution per product and cell, reduced below 2^31.
      constexpr unsigned gap=(1<<24)-PRIME;
      if constexpr(gap<128)v=(v&0xffffff)+(v>>24)*gap;
      else v%=PRIME;
      atomicAdd(sums+row*width+b*n+r.x,v);
    }
  }
};
__global__ void accumulate(Tile tile,const Task* tasks,const View* xs,const int* offsets){
  Task task=tasks[blockIdx.x];
  for(int k=threadIdx.x/32;k<=max(task.degree,task.subtract.last);k+=blockDim.x/32)
    task.run(tile,xs,offsets,k,tile.d);
}
// A warp counts live columns, reserves one contiguous span, then packs it.
__global__ void compact(const U* sums,int rows,int width,Range* spans,Cell* out,int* used){
  int row=(blockIdx.x*blockDim.x+threadIdx.x)/32;
  if(row>=rows)return;
  sums+=row*width;
  int lane=threadIdx.x%32,count=0,start=0;
  for(int j=lane;j<width;j+=32)count+=sums[j]%PRIME!=0;
  for(int s=16;s;s/=2)count+=__shfl_down_sync(~0u,count,s);
  if(!lane){
    if(count)start=atomicAdd(used,count);
    spans[row]={start,count};
  }
  start=__shfl_sync(~0u,start,0);
  for(int j=0;j<width;j+=32){
    int c=j+lane<width?sums[j+lane]%PRIME:0;
    unsigned live=__ballot_sync(~0u,c);
    if(c)out[start+__popc(live&((1u<<lane)-1))]={j+lane,c};
    start+=__popc(live);
  }
}
template<class T> struct Buffer {
  T* ptr=nullptr;
  size_t capacity=0;
  T* get(size_t size,const T* src=nullptr){
    if(size>capacity){
      if(ptr)CK(cudaFree(ptr));
      capacity=std::max(size,capacity*2);
      CK(cudaMalloc(&ptr,capacity*sizeof(T)));
    }
    if(src&&size)CK(cudaMemcpy(ptr,src,size*sizeof(T),cudaMemcpyHostToDevice));
    return ptr;
  }
};
Work contract(const Plan& plan,const int* minimum,int n,int t,int d,
              Range* rows,std::vector<Cell>& out){
  constexpr int capacity=64<<20;
  static Buffer<U> sums;
  static Buffer<Cell> packed;
  static Buffer<Range> spans;
  static Buffer<Task> tasks;
  static Buffer<View> xs;
  static Buffer<int> offsets,cost,used;
  static Buffer<Work> totals;
  static cudaEvent_t start,stop;
  if(!start){
    CK(cudaEventCreate(&start));
    CK(cudaEventCreate(&stop));
  }
  tasks.get(plan.tasks.size(),plan.tasks.data());
  xs.get(plan.xs.size(),plan.xs.data());
  offsets.get(plan.offsets.size(),plan.offsets.data());
  cost.get(n,minimum);
  CK(cudaMemset(totals.get(1),0,sizeof(Work)));
  float elapsed=0;
  int end=(std::min(t,d)+1)*n;
  for(int first=0;first<end;){
    int width=n*(1+std::min(t,d-std::max(first/n,1)));
    int count=std::min(end-first,capacity/width);
    Tile tile{first,count,width,n,d,cost.ptr,sums.get(capacity),totals.ptr};
    spans.get(count);
    packed.get(capacity);
    used.get(1);
    CK(cudaEventRecord(start));
    CK(cudaMemset(tile.sums,0,count*width*sizeof(U)));
    CK(cudaMemset(used.ptr,0,sizeof(int)));
    accumulate<<<plan.tasks.size(),256>>>(tile,tasks.ptr,xs.ptr,offsets.ptr);
    CK(cudaGetLastError());
    compact<<<(count+7)/8,256>>>(tile.sums,count,width,spans.ptr,packed.ptr,used.ptr);
    CK(cudaGetLastError());
    CK(cudaEventRecord(stop));
    int size;
    CK(cudaMemcpy(&size,used.ptr,sizeof(int),cudaMemcpyDeviceToHost));
    float ms;
    CK(cudaEventElapsedTime(&ms,start,stop));
    elapsed+=ms;
    CK(cudaMemcpy(rows+first,spans.ptr,count*sizeof(Range),cudaMemcpyDeviceToHost));
    size_t base=out.size();
    if(base+size>INT32_MAX)abort();
    out.resize(base+size);
    if(size)CK(cudaMemcpy(out.data()+base,packed.ptr,size*sizeof(Cell),cudaMemcpyDeviceToHost));
    for(int i=first;i<first+count;i++)rows[i].start+=base;
    first+=count;
  }
  Work result;
  CK(cudaMemcpy(&result,totals.ptr,sizeof(Work),cudaMemcpyDeviceToHost));
  if(result.products>UINT32_MAX)abort();
  result.milliseconds=elapsed;
  return result;
}
}
#endif
#else
namespace gpu {
using W=uint32_t;
constexpr int CAP=96<<20, LINES=56<<20;
constexpr int MAXPAGES=16<<20, MAXS=4096, MAXB=65;
constexpr int FAN=16;
struct Stripe { int lo,width,base,offset,id; };
struct Info { int letter, start,old,first,direct,end; };
struct Layout { Info info[FAN]; };
struct Result{int i,offset,k,c;};
struct Join{int table,first,stop,base;}; // negative table for old pivots
struct Load{int raw,page,key,table,line;};
void upload(W* p,int nw,int nd);
W* init();
W* extra();
W* other();
int done(W* p);
void submit(W* p,Layout shape,int n,int old,int nw,int nd,int nj,int cnt,const Stripe* stripes,int size,int row);
extern double seconds;
}
#ifndef GPU_HEADER
#include <cuda_runtime.h>
#include <cstdio>
#include <algorithm>
#include <cstdlib>

namespace gpu {
using U=unsigned long long;
constexpr int P=PRIME;
#define CK(stmt) do{cudaError_t err=(stmt);if(err!=cudaSuccess){fprintf(stderr,"CUDA error line %d: %s\n",__LINE__,cudaGetErrorString(err));abort();}}while(0)
static U* sums;
static W *ordered,*second;
constexpr int counts=65538;
W* other(){return second;}
static W *host,*raw,*pages,*mult,*out,*nr;
struct Meta{W key,tag,count,last;};
struct Bin{int count,start,used,limit;};
constexpr int MAXPAIR=48<<20;
struct State{
  U work;
  W total,error;
  Bin bins[MAXS][MAXB];
  int2 diag[MAXS][256];
};
static W *live;
static State *state;
static Meta *meta;
static uint2 *pairs;
static Result* rem;
static cudaStream_t stream;
static cudaEvent_t begin,finish;
double seconds;
W* extra(){W* p;CK(cudaMallocHost(&p,CAP*4));return p;}
W* init(){
  CK(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
  CK(cudaStreamCreateWithFlags(&stream,cudaStreamNonBlocking));
  CK(cudaEventCreate(&begin));
  CK(cudaEventCreate(&finish));
  CK(cudaMallocHost(&host,CAP*4));
  CK(cudaMallocHost(&second,CAP*4));
  CK(cudaMalloc(&raw,CAP*4));
  CK(cudaMalloc(&live,4*(CAP/256+65536)));
  CK(cudaMalloc(&state,sizeof(State)));
  CK(cudaMalloc(&meta,sizeof(Meta)*MAXPAGES));
  CK(cudaMalloc(&pairs,sizeof(uint2)*MAXPAIR));
  CK(cudaMalloc(&pages,size_t(LINES)*128));
  CK(cudaMalloc(&sums,16384*256*8));
  CK(cudaMalloc(&ordered,CAP*4));
  CK(cudaMalloc(&mult,CAP*4));
  CK(cudaMalloc(&out,CAP*4));

  CK(cudaMalloc(&nr,(counts+16384)*4));
  CK(cudaMalloc(&rem,CAP*4));
  return host;
}
__device__ int slot(int i){return i>=MAXPAGES?i-MAXPAGES:i;}
__global__ void tables(W* pages,const Load* v,int n){
  int i=blockIdx.x*blockDim.x+threadIdx.x;
  if(i<n&&v[i].raw<0){
    for(int k=0;k<2*v[i].key;k++)pages[v[i].page*32+k]=0;
  }
}
__global__ void unpack(const W* raw,const Load* v,W* pages,Meta* meta,int n){
  int i=blockIdx.x,x=threadIdx.x;
  Load m=v[i];if(m.raw<0)return;
  W a=m.raw,len=(raw[a]&255)+1;
  W lo=raw[a+1]>>29,hi=raw[a+len]>>29;
  bool diag=m.table<0&&(i+1==n||v[i+1].raw<0||v[i+1].table!=m.table||W(v[i+1].key)>>16!=W(m.key)>>16);
  if(diag){lo=0;hi=7;}
  __shared__ W buf[256];
  buf[x]=buf[x+128]=0;
  __syncthreads();
  for(int j=x;j<len;j+=128){
    W c=raw[a+1+j];buf[c>>24]=c&0xffffff;
  }
  __syncthreads();
  for(int y=x+32*lo;y<32*(hi+1);y+=128)pages[W(m.line)*32+y]=buf[y];
  if(!x){
    int r=W(m.key)>>16;
    int last=i+1==n||v[i+1].raw<0||v[i+1].table!=m.table||W(v[i+1].key)>>16!=r;
    W tag=(W(m.line)&0x3ffffffu)|(lo<<26)|(hi<<29);
    meta[m.page]={W(m.key),tag,len,last?(raw[a+len]>>24)+1:0};
    if(m.table>=0){
      W* z=pages+m.table*32+2*r;
      if(!i||v[i-1].table!=m.table||W(v[i-1].key)>>16!=r||v[i-1].raw<0)z[0]=m.page;
      if(last)z[1]=slot(m.page+1);
    }
  }
}
// V is divided into consecutive ranges of 512 pages. Each V page
// joins every U page of the same row. The second pass fills bins.
template<bool write> __global__ void join(const Join* js,const W* pages,const Meta* meta,
        State* st,uint2* pairs,int row,int np,const W* first){
  Join j=js[blockIdx.x];
  if(write && st->error==0xffffffffu)return;
  U work=0;
  for(int i=j.first+threadIdx.x;i<j.stop;i+=blockDim.x){
     Meta v=meta[slot(i)];int h=v.key>>16;
     int x=j.base+(v.key&255);
     if(j.table<0){
       h+=-1-j.table;
       x=(v.key&255)+first[j.base+((v.key>>8)&255)];
       if(v.last){
          if(!write){st->diag[x][v.last-1]=make_int2(h,v.tag&0x3ffffff);atomicAdd(&st->error,1);}
       }else{
          auto& z=st->bins[x][np];
          if(write)pairs[z.start+atomicAdd(&z.used,1)]=make_uint2(h,v.tag);
          else atomicAdd(&z.count,1);
       }
       continue;
     }
     const W* r=pages+j.table*32+2*h;
     int end=r[1];
     for(int k=r[0];k!=end;k=slot(k+1)){
        Meta u=meta[k];
        int y=int(u.key&255)-row;
        if(y<0||y>=np)continue;
        auto& z=st->bins[x][y];
        if(write)pairs[z.start+atomicAdd(&z.used,1)]=make_uint2(u.tag,v.tag);
        else{atomicAdd(&z.count,1);work+=u.count*v.count;}
     }
  }
  if(!write){
    for(int k=16;k;k>>=1)work+=__shfl_down_sync(~0u,work,k);
    if(threadIdx.x%32==0&&work)atomicAdd(&st->work,work);
  }
}
__global__ void prefix(State* st,int np,int chunk){
  auto b=st->bins[blockIdx.x];
  int i=threadIdx.x;
  if(i<=np&&b[i].count){
    int start=atomicAdd(&st->total,b[i].count);
    b[i].start=start;
    if(start+b[i].count>MAXPAIR)atomicExch(&st->error,0xffffffffu);
  }
  if(!i){
    int end=0;
    for(int k=0;k<np;k++){
       end+=(b[k].count+b[np].count+chunk-1)/chunk;
       b[k].limit=end;
    }
  }
}
struct Set{Stripe s[FAN];};
__global__ void product(const State* st,const uint2* __restrict__ pairs,const W* __restrict__ pages,
 const W* __restrict__ mult,const W* __restrict__ active,int n,Set set,U* sums,int chunk,int old){
  Stripe s=set.s[blockIdx.y];sums+=s.offset*n;
  if(st->error==0xffffffffu)return;
  int np=(n+255)/256;
  const Bin* bins=st->bins[s.base];
  int lane=threadIdx.x%32;
  int cols=(s.width+127)/128;
  // The grid stride is even. Each warp keeps its column for all tasks.
  int c=(blockIdx.x%cols)*128+threadIdx.x/32*32;
  if(c>=s.width)return;
  int nch=bins[np-1].limit;
  int pg=0;
  for(int task=blockIdx.x;task<nch*8*cols;task+=gridDim.x){
    int id=task/(8*cols);
    while(id>=bins[pg].limit)++pg;
    int first=chunk*(id-(pg?bins[pg-1].limit:0));
    int r=pg*256+((task/cols)%8)*32;
    if(r>=n)continue;
    Bin a=bins[pg],b=bins[np];
    U t[4][8]={}; bool any=false;
    unsigned ci=c/32,ri=(r&255)/32;
    int x=(lane%8)*4,y=(lane/8)*8;
    #pragma unroll
    for(int part=0;part<2;part++){
      auto list=pairs+(part?b.start:a.start);
      int a0=first-(part?a.count:0);
      int e=min(part?b.count:a.count,a0+chunk);
      for(int k=max(0,a0);k<e;k+=32){
        uint2 pair=k+lane<e?list[k+lane]:make_uint2(0,0);
        bool ok=part?(active[pg*old+pair.x]&(1u<<(24+ri))):(((pair.x>>26)&7)<=ri&&(pair.x>>29)>=ri);
        W todo=__ballot_sync(~0u,k+lane<e&&((pair.y>>26)&7)<=ci&&(pair.y>>29)>=ci&&ok);
        any|=todo!=0;while(todo){
        int bit=__ffs(todo)-1;
        todo&=todo-1;
        uint2 loc=make_uint2(__shfl_sync(~0u,pair.x,bit),__shfl_sync(~0u,pair.y,bit));
        auto u=part?mult+loc.x*n+r:pages+((((loc.x&0x3ffffff)*32)+(r&255))&0x7fffffffu);
        auto v=pages+((((loc.y&0x3ffffff)*32)+c)&0x7fffffffu);
        uint4 f4=*(const uint4*)(u+x);
        
        uint4 b4=*(const uint4*)(v+y),d=*(const uint4*)(v+y+4);
        W f[4]={f4.x,f4.y,f4.z,f4.w};
        W g[8]={b4.x,b4.y,b4.z,b4.w,d.x,d.y,d.z,d.w};
        #pragma unroll
        for(int i=0;i<4;i++){
          #pragma unroll
          for(int j=0;j<8;j++)t[i][j]+=U(f[i])*g[j];
        }
        }
      }
    }
    if(!any)continue;
    // A unique writer may store a contiguous group of four rows.
    if(a.count+b.count<=chunk){
      #pragma unroll
      for(int j=0;j<8;j++)if(c+y+j<s.width){
        auto p=(ulonglong2*)(sums+(c+y+j)*n+r+x);
        p[0]=make_ulonglong2(t[0][j],t[1][j]);
        p[1]=make_ulonglong2(t[2][j],t[3][j]);
      }
    }else{
      #pragma unroll
      for(int j=0;j<8;j++)if(c+y+j<s.width){
        #pragma unroll
        for(int i=0;i<4;i++){
          auto p=sums+(c+y+j)*n+r+x+i;
          atomicAdd(p,a.count+b.count>65279?t[i][j]%P:t[i][j]);
        }
      }
    }

  }
}
__global__ void reduce(W* dst,const U* sums,int n,Set set){
  Stripe s=set.s[blockIdx.y];int count=n*s.width;
  dst+=s.lo*n;sums+=s.offset*n;
  int i=blockIdx.x*blockDim.x+threadIdx.x;
  if(i<count)dst[i]=sums[i]%P;
}
// Each warp solves for two rows. The lane holding the pivot sends its
// two multipliers to all lanes updating lower columns of this stripe.
__device__ inline void emit(Result* rem,W* nr,int row,int k,W x){
  // The same warp owns a given row. Allocate in decreasing k order.
  // Both calls are unconditional for all 32 lanes of a live warp.
  constexpr W active=~0u;
  W mask=__ballot_sync(active,x!=0);
  if(mask){
    int lane=threadIdx.x%32,lead=__ffs(active)-1;
    W base=lane==lead?atomicAdd(nr,__popc(mask)):0;
    W off=lane==lead?atomicAdd(nr+counts+row,__popc(mask)):0;
    W pos=__popc(mask&((~1u)<<lane));
    W i=__shfl_sync(active,base,lead)+pos;
    int j=__shfl_sync(active,off,lead)+pos;
    if(x&&i<CAP/4)rem[i]={row,j,k,int(x)};
  }
}
__global__ void triangular(const State* __restrict__ st,const W* __restrict__ pages,
  const U* __restrict__ tmp,W* __restrict__ mult,Result* rem,W* nr,int n,Set set,W* active,int old){
  Stripe s=set.s[blockIdx.y];tmp+=s.offset*n;
  int lane=threadIdx.x%32;
  int row=2*((blockIdx.x*blockDim.x+threadIdx.x)/32);
  if(row>=n)return;
  U a[8]={},b[8]={};
  #pragma unroll
  for(int h=0;h<8;h++){
    int k=32*h+lane;
    if(k<s.width){
      auto v=*(const ulonglong2*)(tmp+k*n+row);
      a[h]=v.x;b[h]=v.y;
    }
  }
  #pragma unroll
  for(int h=7;h>=0;--h){
    int k=h*32+lane;
    int pivot=k<s.width?st->diag[s.base][k].x:-1;
    W mask=__ballot_sync(~0u,pivot>=0);
    while(mask){
      int bit=31-__clz(mask);
      mask^=1u<<bit;
      int p=__shfl_sync(~0u,pivot,bit);

      W x=0,y=0;
      if(lane==bit){
        x=a[h]%P;y=b[h]%P;
        x=x?P-x:0;y=y?P-y:0;
        *(uint2*)(mult+n*p+row)=make_uint2(x,y);
        if(x|y)atomicOr(active+(row/256)*old+p,1u<<(24+(row%256)/32));
      }
      x=__shfl_sync(~0u,x,bit);y=__shfl_sync(~0u,y,bit);
      if(!(x|y))continue;
      int g=st->diag[s.base][32*h+bit].y;
      #pragma unroll
      for(int l=0;l<=h;l++){
        auto v=pages[32*g+32*l+lane];
        a[l]+=U(x)*v;b[l]+=U(y)*v;
      }
    }
    {
      W x=pivot<0&&k<s.width?a[h]%P:0,y=pivot<0&&k<s.width?b[h]%P:0;
      emit(rem,nr,s.id*n+row,s.lo+k,x);
      emit(rem,nr,s.id*n+row+1,s.lo+k,y);
    }
  }
}
__global__ void combine(W* out,const W* mult,int n,W* nr,int step){
  int i=blockIdx.x*blockDim.x+threadIdx.x;
  if(i<n){
    W x=out[i]+P-mult[i];out[i]=x>=P?x-P:x;
    int nz=__popc(__ballot_sync(~0u,mult[i]!=0));
    if(nz&&threadIdx.x%32==0)atomicAdd(nr+1+i/step,nz);
  }
}
__global__ void transpose(const W* out,W* ordered,int n,int old){
  __shared__ W t[32][33];
  int i=threadIdx.x,j=threadIdx.y;
  int x=blockIdx.x*32,y=blockIdx.y*32;
  for(int k=j;k<32;k+=8)if(y+k<old)t[k][i]=out[(y+k)*n+x+i];
  __syncthreads();
  for(int k=j;k<32;k+=8)if(y+i<old)ordered[(x+k)*old+y+i]=t[i][k];
}
// Pack each row in the host page format. The header for every row holds
// direct offset, direct word count, then number of residual entries.
// Residuals immediately follow the direct words. Only the first two
// words are shared counters (payload end, residual count).
__global__ void encode(W* packed,const W* ordered,const W* nr,int n,int stride,Layout shape){
  auto h=shape.info[blockIdx.y];
  int old=h.old,letter=h.letter;
  int row=(blockIdx.x*blockDim.x+threadIdx.x)/32,lane=threadIdx.x%32;
  if(row>=n)return;
  // Too many residuals => the CPU reruns this range. Keep the
  // offset counter bounded even on an oversized, discarded result.
  if(nr[0]>CAP/4)return;
  W count=0;
  auto v=ordered+row*stride+h.start;row+=n*blockIdx.y;
  for(int i=0;i<old;i+=256){
    W nnz=0;
    #pragma unroll
    for(int b=0;b<256;b+=32){
      int k=i+b+lane;
      nnz+=__popc(__ballot_sync(~0u,k<old&&v[k]));
    }
    count+=nnz+3*(nnz!=0);
  }
  int r=nr[counts+row];
  int offset=lane==0?atomicAdd(packed,count+2*r):0;
  offset=__shfl_sync(~0u,offset,0);
  if(lane==0){
    packed[2+3*row]=offset;packed[3+3*row]=count;packed[4+3*row]=r;
  }
  if(offset+count>CAP)return;
  for(int i=0;i<old;i+=256){
    int nnz=0;
    #pragma unroll
    for(int b=0;b<256;b+=32){
      int k=i+b+lane;W c=k<old?v[k]:0;
      W mask=__ballot_sync(~0u,c!=0);
      if(c)packed[offset+1+nnz+__popc(mask&((1u<<lane)-1))]=(W(k)<<24)|c;
      nnz+=__popc(mask);
    }
    if(nnz){
      if(!lane)packed[offset]=(letter<<20)|i|(nnz-1);
      if(!lane)packed[offset+nnz+1]=packed[offset+nnz+2]=0;
      offset+=nnz+3;
    }
  }
}
__global__ void scatter(const State *st,W* packed,const Result* rem,const W* nr,int n,int old){
  int i=blockIdx.x*blockDim.x+threadIdx.x;
  if(i==0){
    packed[1]=nr[0];
    auto h=packed+2+3*n+old;
    h[0]=st->work;h[1]=st->work>>32;h[2]=st->total;h[3]=st->error;
  }
  if(i<old)packed[2+3*n+i]=nr[1+i];
  if(packed[0]>CAP||nr[0]>CAP/4)return;
  for(;i<nr[0];i+=gridDim.x*blockDim.x){
    auto x=rem[i];
    int p=packed[2+3*x.i]+packed[3+3*x.i]+2*x.offset;
    packed[p]=x.k;packed[p+1]=x.c;
  }
}
static int initial;
__global__ void setheader(W* p,int value){*p=value;}
void upload(W* p,int nw,int nd){
  CK(cudaMemcpyAsync(raw,p,(nw+5*nd)*4,cudaMemcpyHostToDevice,stream));
  auto v=(const Load*)(raw+nw);
  tables<<<(nd+127)/128,128,0,stream>>>(pages,v,nd);
  unpack<<<nd,128,0,stream>>>(raw,v,pages,meta,nd);
  CK(cudaStreamSynchronize(stream));
}
static int check;
void submit(W* p,Layout shape,int n,int old,int nw,int nd,int nj,int cnt,const Stripe* stripes,int size,int row){
  host=p;
  CK(cudaEventRecord(begin,stream));
  CK(cudaMemcpyAsync(raw,host,(nw+5*nd+4*nj)*4,cudaMemcpyHostToDevice,stream));
  CK(cudaMemsetAsync(live,0,4*((n+255)/256)*old,stream));
  CK(cudaMemsetAsync(nr,0,4*(counts+cnt*n),stream));
  CK(cudaMemsetAsync(state,0,16+size*MAXB*sizeof(Bin),stream));
  CK(cudaMemsetAsync(state->diag,255,size*256*sizeof(int2),stream));
  if(nd){
    auto v=(const Load*)(raw+nw);
    tables<<<(nd+127)/128,128,0,stream>>>(pages,v,nd);
    unpack<<<nd,128,0,stream>>>(raw,v,pages,meta,nd);
  }
  auto list=(const Join*)(raw+nw+5*nd);
  join<false><<<nj,128,0,stream>>>(list,pages,meta,state,pairs,row,(n+255)/256,raw);
  int chunk=n>=4096?256:n>=2048?128:n>=768?64:32;
  prefix<<<size,96,0,stream>>>(state,(n+255)/256,chunk);
  join<true><<<nj,128,0,stream>>>(list,pages,meta,state,pairs,row,(n+255)/256,raw);
  for(int phase=0;phase<=1;phase++){
    int height=0;
    for(int j=0;j<cnt;j++){
      auto h=shape.info[j];height=std::max(height,phase?h.direct-h.first:h.end-h.direct);
    }
    for(int i=height-1;i>=0;--i){
      Set set;
      int l=0,area=0,w=0;
      for(int j=0;j<cnt;j++){
        auto h=shape.info[j];
        int k=(phase?h.first:h.direct)+i;
        if(k>=(phase?h.direct:h.end))continue;
        auto s=stripes[k];if(s.width<=0)continue;
        s.id=j;s.base=k;s.offset=area;set.s[l++]=s;area+=s.width;w=std::max(w,s.width);
      }
      if(!l)continue;
      CK(cudaMemsetAsync(sums,0,n*area*8,stream));
      int grid=std::min(1200,std::max(128,n/2));
      product<<<dim3(grid,l),128,0,stream>>>(state,pairs,pages,mult,live,n,set,sums,chunk,old);
      if(!phase)triangular<<<dim3((n+7)/8,l),128,0,stream>>>(state,pages,sums,mult,rem,nr,n,set,live,old);
      else reduce<<<dim3((n*w+255)/256,l),256,0,stream>>>(out,sums,n,set);
    }
  }
  combine<<<(n*old+255)/256,256,0,stream>>>(out,mult,n*old,nr,n);
  transpose<<<dim3(n/32,(old+31)/32),dim3(32,8),0,stream>>>(out,ordered,n,old);
  // Use the dead direct buffer for the compressed result.
  int header=6+3*cnt*n+old;check=header-1;
  setheader<<<1,1,0,stream>>>(out,header);
  encode<<<dim3((n+3)/4,cnt),128,0,stream>>>(out,ordered,nr,n,old,shape);
  scatter<<<std::max(512,(old+255)/256),256,0,stream>>>(state,out,rem,nr,n*cnt,old);
  CK(cudaPeekAtLastError());
  initial=std::min(CAP,header+n*old*3/4);
  CK(cudaMemcpyAsync(host,out,initial*4,cudaMemcpyDeviceToHost,stream));
  CK(cudaEventRecord(finish,stream));
}
int done(W* p){
  CK(cudaStreamSynchronize(stream));
  float ms;
  CK(cudaEventElapsedTime(&ms,begin,finish));seconds+=ms*.001;
  if(!p)return 0;
  if(p[check]==0xffffffffu||p[0]>CAP||p[1]>CAP/4)return -1;
  if(p[0]>W(initial)){
    CK(cudaMemcpyAsync(p+initial,out+initial,(p[0]-initial)*4,cudaMemcpyDeviceToHost,stream));
    CK(cudaStreamSynchronize(stream));
  }
  return p[0];
}
}
#endif
#endif

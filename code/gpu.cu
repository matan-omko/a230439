// CUDA kernels for solver.cpp -DGPU (see README.md). solver.cpp includes the
// declarations below with GPU_HEADER defined; nvcc compiles the rest.
#include <cstdint>
namespace gpu {
using W=uint32_t;
constexpr int CAP=96<<20, MAXLOAD=1536<<10, MAXPAGES=1<<22;
struct Stripe {
 int lo, width, pairs, lower, count, diag;
};
struct Result{int i,offset,k,c;};
W* init();
W* other();
int done(W* p);
void submit(W* p,int letter,int n,int old,int nw,int nd,int head,const Stripe* stripes,int size,bool first,bool final);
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
static W *host,*raw,*desc,*pages,*mult,*out,*tmp,*nr;
static Result* rem;
static cudaStream_t stream;
static cudaEvent_t begin,finish;
double seconds;
W* init(){
  CK(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
  CK(cudaStreamCreateWithFlags(&stream,cudaStreamNonBlocking));
  CK(cudaEventCreate(&begin));
  CK(cudaEventCreate(&finish));
  CK(cudaMallocHost(&host,CAP*4));
  CK(cudaMallocHost(&second,CAP*4));
  CK(cudaMalloc(&raw,CAP*4));
  CK(cudaMalloc(&desc,MAXLOAD*4));
  CK(cudaMalloc(&pages,size_t(MAXPAGES)*1024));
  CK(cudaMalloc(&sums,16384*256*8));
  CK(cudaMalloc(&ordered,CAP*4));
  CK(cudaMalloc(&mult,CAP*4));
  CK(cudaMalloc(&out,CAP*4));
  CK(cudaMalloc(&tmp,16384*256*4));
  CK(cudaMalloc(&nr,(counts+16384)*4));
  CK(cudaMalloc(&rem,CAP*4));
  return host;
}
__global__ void unpack(const W* raw,const W* desc,W* pages,int count,int head){
  int i=blockIdx.x;
  if(i>=count)return;
  W a=desc[i],len=(raw[a]&255)+1;
  W *p=pages+((i+head)&(MAXPAGES-1))*256;
  __shared__ W buf[256];
  buf[threadIdx.x]=0;
  __syncthreads();
  if(threadIdx.x<len){
    W v=raw[a+1+threadIdx.x];
    buf[v>>24]=v&0xffffff;
  }
  __syncthreads();
  p[threadIdx.x]=buf[threadIdx.x];
}
// One warp computes a 32-by-32 tile. Products in either list have a
// common destination. The first list contains raw outer products and
// the second references negated multipliers from higher stripes.
template<bool split> __global__ void product(const W* __restrict__ raw,const W* __restrict__ pages,
    W* __restrict__ dst,const W* __restrict__ mult,int n,Stripe s,U* sums,int chunk,bool fold){
  int lane=threadIdx.x%32;
  int r=blockIdx.x*32,c=(blockIdx.y*(blockDim.x/32)+threadIdx.x/32)*32;
  if(c>=s.width)return;
  U t[4][8]={};
  unsigned cmask=1u<<(24+c/32),rmask=1u<<(24+((r&255)/32));
  int start=raw[s.pairs+r/256],stop=raw[s.pairs+r/256+1];
  int direct=(stop-start)/2;
  int first=split?blockIdx.z*chunk:0;
  if(split&&first>=direct+s.count)return;
  int x=(lane%8)*4,y=(lane/8)*8;
  for(int part=0;part<2;part++){
    int num=part?s.count:(stop-start)/2;
    auto list=(const uint2*)(raw+(part?s.lower:start));
    int a0=first-(part?direct:0);
    int e=split?min(num,a0+chunk):num;
    for(int k=split?max(0,a0):0;k<e;k++){
      uint2 loc=list[k];
      if(!(loc.y&cmask)||(!part&&!(loc.x&rmask)))continue;
      loc.x&=MAXPAGES-1;loc.y&=MAXPAGES-1;
      auto u=part?mult+loc.x*n+r:pages+loc.x*256+(r&255);
      auto v=pages+loc.y*256+c;
      uint4 a=*(const uint4*)(u+x);
      if(part&&!__any_sync(~0u,a.x|a.y|a.z|a.w))continue;
      uint4 b=*(const uint4*)(v+y),d=*(const uint4*)(v+y+4);
      W f[4]={a.x,a.y,a.z,a.w};
      W g[8]={b.x,b.y,b.z,b.w,d.x,d.y,d.z,d.w};
      #pragma unroll
      for(int i=0;i<4;i++){
        #pragma unroll
        for(int j=0;j<8;j++)t[i][j]+=U(f[i])*g[j];
      }
    }
  }
  #pragma unroll
  for(int j=0;j<8;j++){
    if(c+y+j<s.width){
      if(split){
        #pragma unroll
        for(int u=0;u<4;u++)atomicAdd(sums+(c+y+j)*n+r+x+u,fold?t[u][j]%P:t[u][j]);
        continue;
      }
      uint4 a;
      a.x=t[0][j]%P;a.y=t[1][j]%P;a.z=t[2][j]%P;a.w=t[3][j]%P;
      *(uint4*)(dst+(c+y+j)*n+r+x)=a;
    }
  }
}
__global__ void reduce(W* dst,const U* sums,int count){
  int i=blockIdx.x*blockDim.x+threadIdx.x;
  if(i<count)dst[i]=sums[i]%P;
}
void launch(Stripe s,int n,bool direct){
  auto dst=direct?out+s.lo*n:tmp;
  int chunk=n>=4096?256:128;
  int largest=s.count;
  for(int i=0;i<(n+255)/256;i++)
    largest=std::max(largest,int(s.count+(host[s.pairs+i+1]-host[s.pairs+i])/2));
  // Fold each partial sum before the atomic add if the combined
  // length can exceed the safe count for a 24-bit modulus.
  int parts=(largest+chunk-1)/chunk;
  if(parts>65535)abort();
  if(parts>1){
    CK(cudaMemsetAsync(sums,0,n*s.width*8,stream));
    product<true><<<dim3(n/32,(s.width+127)/128,parts),128,0,stream>>>(raw,pages,dst,mult,n,s,sums,chunk,largest>65535);
    reduce<<<(n*s.width+255)/256,256,0,stream>>>(dst,sums,n*s.width);
  }else product<false><<<dim3(n/32,(s.width+127)/128),128,0,stream>>>(raw,pages,dst,mult,n,s,nullptr,0,false);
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
__global__ void triangular(const W* __restrict__ raw,const W* __restrict__ pages,
  const W* __restrict__ tmp,W* __restrict__ mult,Result* rem,W* nr,int n,Stripe s){
  int lane=threadIdx.x%32;
  int row=2*((blockIdx.x*blockDim.x+threadIdx.x)/32);
  if(row>=n)return;
  U a[8]={},b[8]={};
  #pragma unroll
  for(int h=0;h<8;h++){
    int k=32*h+lane;
    if(k<s.width){
      auto v=*(const uint2*)(tmp+k*n+row);
      a[h]=v.x;b[h]=v.y;
    }
  }
  #pragma unroll
  for(int h=7;h>=0;--h){
    int k=h*32+lane;
    int pivot=k<s.width?int(raw[s.diag+k*2]):-1;
    W mask=__ballot_sync(~0u,pivot>=0);
    while(mask){
      int bit=31-__clz(mask);
      mask^=1u<<bit;
      int p=__shfl_sync(~0u,pivot,bit);
      int g=raw[s.diag+(32*h+bit)*2+1];
      W x=0,y=0;
      if(lane==bit){
        x=a[h]%P;y=b[h]%P;
        x=x?P-x:0;y=y?P-y:0;
        *(uint2*)(mult+n*p+row)=make_uint2(x,y);
      }
      x=__shfl_sync(~0u,x,bit);y=__shfl_sync(~0u,y,bit);
      #pragma unroll
      for(int l=0;l<=h;l++){
        auto v=pages[256*g+32*l+lane];
        a[l]+=U(x)*v;b[l]+=U(y)*v;
      }
    }
    {
      W x=pivot<0&&k<s.width?a[h]%P:0,y=pivot<0&&k<s.width?b[h]%P:0;
      emit(rem,nr,row,s.lo+k,x);
      emit(rem,nr,row+1,s.lo+k,y);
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
__global__ void encode(W* packed,const W* ordered,const W* nr,int n,int old,int letter){
  int row=(blockIdx.x*blockDim.x+threadIdx.x)/32,lane=threadIdx.x%32;
  if(row>=n)return;
  // Too many residuals => the CPU reruns this range. Keep the
  // offset counter bounded even on an oversized, discarded result.
  if(nr[0]>CAP/4)return;
  W count=0;
  auto v=ordered+row*old;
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
__global__ void scatter(W* packed,const Result* rem,const W* nr,int n,int old){
  int i=blockIdx.x*blockDim.x+threadIdx.x;
  if(i==0)packed[1]=nr[0];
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
void submit(W* p,int letter,int n,int old,int nw,int nd,int head,const Stripe* stripes,int size,bool first,bool final){
  host=p;
  CK(cudaEventRecord(begin,stream));
  CK(cudaMemcpyAsync(raw,host,nw*4,cudaMemcpyHostToDevice,stream));
  if(nd)CK(cudaMemcpyAsync(desc,host+nw,nd*4,cudaMemcpyHostToDevice,stream));
  if(first)CK(cudaMemsetAsync(nr,0,4*(counts+n),stream));
  if(nd)unpack<<<nd,256,0,stream>>>(raw,desc,pages,nd,head);
  for(int i=size-1;i>=0;--i){
    auto s=stripes[i];bool direct=s.diag<0;
    launch(s,n,direct);
    if(!direct)triangular<<<(n+7)/8,128,0,stream>>>(raw,pages,tmp,mult,rem,nr,n,s);
  }
  if(!final){CK(cudaEventRecord(finish,stream));return;}
  combine<<<(n*old+255)/256,256,0,stream>>>(out,mult,n*old,nr,n);
  transpose<<<dim3(n/32,(old+31)/32),dim3(32,8),0,stream>>>(out,ordered,n,old);
  // Use the dead direct buffer for the compressed result.
  int header=2+3*n+old;
  setheader<<<1,1,0,stream>>>(out,header);
  encode<<<(n+3)/4,128,0,stream>>>(out,ordered,nr,n,old,letter);
  scatter<<<std::max(512,(old+255)/256),256,0,stream>>>(out,rem,nr,n,old);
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
  if(p[0]>CAP||p[1]>CAP/4)return -1;
  if(p[0]>initial){
    CK(cudaMemcpyAsync(p+initial,out+initial,(p[0]-initial)*4,cudaMemcpyDeviceToHost,stream));
    CK(cudaStreamSynchronize(stream));
  }
  return p[0];
}
}
#endif

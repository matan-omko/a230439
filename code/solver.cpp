// Symmetric two-composition DP. Each size bound d has its own spaces B[d][o].
// E[d,o][i] is the partner of basis vector i, encoded as first letter + suffix id.
// D=E+transpose(E). Words may end early. The terminal rule determines the rank.
#include<bits/stdc++.h>
#include<sys/resource.h>
#include<omp.h>
#ifdef FOREST
#include<fcntl.h>
#include<sys/mman.h>
#include<unistd.h>
#endif
using namespace std;
#ifndef PRIME
#define PRIME 1000003
#endif
constexpr int P=PRIME, M=205, sh=20, mask=(1<<sh)-1;
constexpr bool isprime(int p) {
    if (p < 3 || p%2==0) return false;
    for(int i=3;i*i<=p;i+=2)if(p%i==0)return false;
    return true;
}
static_assert(P < (1<<24) && isprime(P), "use an odd prime below 2^24");
constexpr unsigned long long safe = ULLONG_MAX / (P-1) / (P-1) - 2;
int N;
using U=unsigned long long;
inline int mul(int a,int b){return U(a)*b%P;}
inline int add(int a,int b){a+=b;return a>=P?a-P:a;}
int inv(int a){int v=1;for(int x=P-2;x;x>>=1,a=mul(a,a))if(x&1)v=mul(a,v);return v;}
// A word distribution is sparse in (first part, index in the suffix
// space). Key 0 denotes epsilon. All pivots have coefficient one.
// No distribution is reduced against a space of another weight budget
// or odd count. Suffix spaces only grow until their layer is reached.
struct Item{int k,v;};
using V=vector<Item>;
#include <immintrin.h>
// Each page encodes up to 256 nonzeros of one letter, aligned on 256 ids.
// First word = aligned key + (count-1), then (low 8 bits of id, residue).
// With -DGPU, T=2 trailing words pad each page (the device layout).
#ifdef GPU
constexpr int T=2;
#else
constexpr int T=0;
#endif
using W=uint32_t;
#ifdef FOREST
// The ordinary vector lifetime also owns the extent on disk. No names survive
// an interrupted pass. Preallocate before mapping so ENOSPC is reported here,
// not as a SIGBUS during elimination. Leave small allocations with malloc.
const char* const scratch=getenv("FOREST_SCRATCH");
atomic<size_t> mappedBytes{0},peakMapped{0};
struct PageAllocator {
  using value_type=W;
  template<class> struct rebind {using other=PageAllocator;};
  static bool backed(size_t n){return scratch && n>=8192;}
  W* allocate(size_t n){
    if(!backed(n))return allocator<W>().allocate(n);
    size_t bytes=n*sizeof(W);
    int fd=open(scratch,O_TMPFILE|O_RDWR|O_CLOEXEC,0600);
    if(fd<0){perror(scratch);_exit(1);}
    int err=posix_fallocate(fd,0,bytes);
    if(err){errno=err;perror(scratch);_exit(1);}
    void* p=mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);
    if(p==MAP_FAILED){perror("mmap");_exit(1);}
    close(fd);
    size_t current=(mappedBytes+=bytes),peak=peakMapped;
    while(current>peak&&!peakMapped.compare_exchange_weak(peak,current)){}
    return static_cast<W*>(p);
  }
  void deallocate(W* p,size_t n){
    if(!backed(n))return allocator<W>().deallocate(p,n);
    if(munmap(p,n*sizeof(W)))abort();
    mappedBytes-=n*sizeof(W);
  }
  bool operator==(const PageAllocator&)const{return true;}
  bool operator!=(const PageAllocator&)const{return false;}
};
using Row=vector<W,PageAllocator>;
#else
using Row=vector<W>;
#endif
using Ptr=const W*;
constexpr int L=256;
inline int len(W h){return (h&255)+1;}
inline int base(W h){return h&~255u;}
inline int id(W x){return x>>24;}
inline int val(W x){return x&0xffffff;}
inline Ptr nextp(Ptr p){return p+len(*p)+1+T;}
size_t packedWords(const V& v){
  size_t words=v.size();
  int last=-1;
  for(auto e:v)if(base(e.k)!=last){last=base(e.k);words+=1+T;}
  return words;
}
void pack(Row& r,const V& v,int head=0){
  int last=-1,at=0;
  for(auto [k,c]:v){
    int b=base(k);
    if(b!=last){
      if(last!=-1)for(int t=0;t<T;t++)r.push_back(0);
      last=b;at=r.size();r.push_back((head<<sh)|b);
    }else ++r[at];
    r.push_back((W(k)<<24)|c);
  }
  if(last!=-1)for(int t=0;t<T;t++)r.push_back(0);
}
struct Ticket{int width=0;U serial=0,line=0;int table=0,start=0,end=0;};
struct Group{int start,end;Ticket ticket;};
struct Space{
 vector<Group> groups;
 vector<int> weight; int maxcol[M]={};
 vector<Row> R;
 vector<int> pivot;
 int size()const{return R.size();}
 void insert(V&& v){
   if(size()>mask)abort();
   for(auto [k,c]:v)maxcol[k>>sh]=max(maxcol[k>>sh],int(k&mask)+1);
   pivot.push_back(v.back().k);weight.push_back(v.size());
   Row r; r.reserve(packedWords(v));pack(r,v);
   R.push_back(move(r));
 }
} B[M][3];

// Group storage by last possible use. A slice with head h cannot
// participate after q=h, nor after q=max head of the opposite row.
// A pair looked up in gather has both lifetimes >= q by construction.
struct Slice{Ptr p;int words;int life=0;};
struct Column{
 Ticket ticket;
 U words=0;
 Row data;
 vector<Row> slabs;
 vector<Slice> off;
 void clear(){vector<Row>().swap(slabs);Row().swap(data);vector<Slice>().swap(off);}
};
struct Source{
 Column x[M],y[M];
 int n=0;
 void load(Column *cols,vector<Row>& v,const vector<int>& limit){
   size_t cnt[M]={};bool seen[M]={};
   for(int i=0;i<n;i++)if(limit[i]){
     auto& r=v[i];
     for(size_t k=0;k<r.size();k+=len(r[k])+1+T){
       int h=r[k]>>sh;
       seen[h]=true;
       cnt[min(h,limit[i])]+=len(r[k])+1+T;
     }
   }
   for(int h=1;h<M;h++){
     if(cnt[h])cols[h].data.reserve(cnt[h]);
     if(seen[h])cols[h].off.resize(n);
   }
   for(int i=0;i<n;i++){
     auto& r=v[i];
     if(limit[i])for(size_t k=0;k<r.size();){
       int h=r[k]>>sh;
       size_t a=k;
       do{k+=len(r[k])+1+T;}while(k<r.size()&&int(r[k]>>sh)==h);
       if(!h)continue;
       auto& z=cols[min(h,limit[i])].data;
       cols[h].off[i]={z.data()+z.size(),int(k-a),min(h,limit[i])}; cols[h].words+=k-a;
       z.insert(z.end(),r.begin()+a,r.begin()+k);
     }
     Row().swap(r);
   }
 }
 static vector<int> limits(const vector<Row>& v,int n){
   vector<int> ans(n);
   for(int i=0;i<n;i++){
      auto& r=v[i];
      for(size_t k=0;k<r.size();k+=len(r[k])+1+T)ans[i]=r[k]>>sh;
   }
   return ans;
 }
} src[M][3];
vector<Row> E[M][3];
// u is one page. [v,ve) is the entire opposite head slice.
// Every pair of coefficients is visited exactly once. Grouping by
// u page prevents tasks from scanning unrelated row ranges.
struct Outer{Ptr u,v,ve;int b;};
struct Part{Ptr p;int k,h;};
struct Stripe{
  int lo,hi;
  vector<Part> lower;
};
struct Input{Column *u,*v;int b,q;};
struct Job{
  vector<Input> refs; U estimate=0;
  int m; bool cpu=false; W* loan=nullptr; U oldwork=0;
  int first[M+1];

  int a,o,old,n,width,off[M+2];
  Space *dst;
  vector<V> out,rem;
  struct Received{Ptr direct=nullptr;int words=0,nrem=0;};
  vector<Received> packed;
  vector<Row> buffers;
  vector<Row> slabs;
  vector<int> piv,nnz;
  vector<Stripe> stripes;
  vector<Ptr> diag;
  struct Page{vector<Outer> ops;U cost=0;};
  vector<Page> pages;
  U work=0,elim=0;
};
U work=0,elim=0,scan=0;
struct Batch{Job* j; int lo,hi; U cost;};
// CPU path for small or oversized jobs. Materialize only on demand.
void prepare(Job& j){
  if(!j.pages.empty())return;
  int old=j.old,n=j.n;
  j.diag.resize(old);j.nnz.resize(old);
  for(int h=0;h<old;h++){
    int k=j.dst->pivot[h],col=j.off[k>>sh]+(k&mask);
    auto &r=j.dst->R[h];
    for(Ptr p=r.data();p<r.data()+r.size();p=nextp(p)){
      j.nnz[h]+=len(*p);if(base(*p)==base(k)){j.diag[h]=p;break;}
      j.stripes[j.first[*p>>sh]+((*p&mask)/L)].lower.push_back({p,col,h});
    }
  }
  j.pages.resize((n+L-1)/L);
  sort(j.refs.begin(),j.refs.end(),[](Input a,Input b){return a.b<b.b;});
  j.work=0;
  for(auto [z,w,b,q]:j.refs)for(int i=0;i<(int)z->off.size();i++){
    auto a=z->off[i],c=w->off[i];
    if(a.life<q||c.life<q)continue;
    Ptr v=c.p,ve=v+c.words;
    int ny=0;for(auto p=v;p<ve;p=nextp(p))ny+=len(*p);
    for(Ptr u=a.p;u<a.p+a.words;u=nextp(u)){
      auto& pg=j.pages[(*u&mask)/L];
      pg.ops.push_back({u,v,ve,b});
      j.work+=U(len(*u))*ny;pg.cost+=len(*u)*U(ve-v);
    }
  }
}
// Only the boundary sees which compositions were put into row zero.
struct Paths {
  static constexpr int total=2;
  static int grade(int head){return head%2;}
  bool endpoint;
  int parity;
  void seed() const;
  void score(int d) const;
};
struct Forests {
  static constexpr int total=0;
  static int grade(int){return 0;}
  void seed() const;
  void score(int d);
  struct Weights {int even=0,odd=0;};
  vector<Weights> pending;
  int freeLast[M]={};
};
template<class Boundary>
void gather(int d,Job jobs[][M],vector<Job*>& Q){
  for(int q=1;q<=N-d;q++)for(int o=0;o<=Boundary::total;o++){
    auto& s=src[d+q][o];
    if(!s.n)continue;
    auto emit=[&](int t,Column& z,Column* cols){
      t-=Boundary::grade(q);
      if(t<0||!z.words)return;
      for(int y=q+1;y<=d+q;y++){
        auto& w=cols[y];if(!w.words)continue;
        int k=y-q,b=q%k,a=k-b;
        auto& j=jobs[t][a];
        if(j.refs.empty()){j.o=t;j.a=a;Q.push_back(&j);}
        j.refs.push_back({&z,&w,b,q});
        j.estimate+=(z.words*w.words+s.n-1)/s.n;
      }
    };
    emit(o,s.x[q],s.y);emit(Boundary::total-o,s.y[q],s.x);
  }
  sort(Q.begin(),Q.end(),[](auto x,auto y){return x->estimate>y->estimate;});
#ifdef GPU
  constexpr double threshold=0.65e6;  // smaller jobs stay on the CPU
#else
  constexpr double threshold=HUGE_VAL;
#endif
  #pragma omp parallel for schedule(dynamic,1) if(Q.size()>5)
  for(int z=0;z<(int)Q.size();z++){
    auto& j=*Q[z];
    int a=j.a,o=j.o,t=Boundary::total-o-Boundary::grade(a),m=j.m=d-a;
    assert(t>=0);
    j.dst=&B[m][t];
    int n=j.n=B[d][o].size();j.out.resize(n);j.rem.resize(n);
    int old=j.old=j.dst->size();int* off=j.off;
    int width=old+1;off[0]=old;
    for(int b=1;b<=m;b++){
      off[b]=width;
      if(Boundary::grade(b)<=t)width+=B[m-b][t-Boundary::grade(b)].size();
    }
    j.width=off[m+1]=width;
    if(U(max(n,old))+2>=safe)abort();
    j.piv.assign(width,-1);
    for(int b=0;b<=m;b++){
      j.first[b]=j.stripes.size();
      for(int i=off[b];i<off[b+1];i+=L)j.stripes.push_back({i,min(i+L,off[b+1]),{}});
    }
    for(int h=0;h<old;h++){
      int k=j.dst->pivot[h],col=off[k>>sh]+(k&mask);
      assert(j.piv[col]==-1);j.piv[col]=h;
    }
    j.cpu=j.estimate<threshold;
#ifdef GPU
    // Device page keys have 16 bits each for source row and suffix id.
    for(auto [u,v,k,q]:j.refs)
      if(u->off.size()>65536 || (k && off[k+1]-off[k]>65536))j.cpu=true;
#endif
    if(j.cpu)prepare(j);
  }
}
// One 32-row task uses two 16-lane vectors. Keep all updates
// to a 256-column elimination stripe in a 32 KiB accumulator window.
constexpr int TILE=32,A=16;
static_assert(L%TILE==0 && TILE%A==0 && A%4==0);
struct alignas(64) Vec{U x[A];};
inline __attribute__((always_inline)) void axpy(Vec* __restrict w,const Vec& f,Ptr p,int n){
   __m256i m[A/4];
   for(int t=0;t<A/4;t++)m[t]=_mm256_load_si256((__m256i*)f.x+t);
   for(int k=0;k<n;++k){
     // Extract the id and broadcast the packed word independently.
     auto q=(__m256i*) &w[reinterpret_cast<const unsigned char*>(p)[4*k+3]];
     asm("" : "+r"(q)); // share one address across the AVX2 stores
     auto v=_mm256_and_si256(_mm256_set1_epi32(p[k]),_mm256_set1_epi32(0xffffff));
     for(int t=0;t<A/4;t++)_mm256_store_si256(q+t,_mm256_add_epi64(_mm256_load_si256(q+t),_mm256_mul_epu32(m[t],v)));
   }
}
// Keep the vector loops aligned independently of the boundary instantiations.
__attribute__((aligned(64))) U run(const Batch& task){
  auto& j=*task.j;int lo=task.lo,hi=task.hi,old=j.old,width=j.width;
  const int blocks=(hi-lo+A-1)/A;
  static thread_local vector<Vec> buf;
  static thread_local vector<unsigned char> live;
  if((int)live.size()<old)live.resize(old);
  size_t cells=size_t(blocks)*width;
  if(buf.size()<cells)buf.resize(cells+cells/8);
  memset(buf.data(),0,cells*sizeof(Vec));
  int last=-1;U count=0;
  int start=lo%L,end=start+hi-lo;
  for(auto& g:j.pages[lo/L].ops){
     Ptr p=g.u+1,pe=p+len(*g.u);
     if(id(*p)>=end||id(pe[-1])<start)continue;
     if(g.b!=last){last=g.b;count=0;}
     // Each output cell gets at most one product per outer block,
     // then at most one per old pivot. Fresh elimination starts from
     // reduced residues and uses at most n additional products.
     if(count++>=safe-old-1){
       int left=last?j.off[last]:0,right=last?j.off[last+1]:old;
       for(int z=0;z<blocks;z++)for(int k=left;k<right;k++)for(auto& x:buf[z*width+k].x)x%=P;
       count=1;
     }
     if(id(*p)<start)p=len(*g.u)==L?p+start:lower_bound(p,pe,W(start)<<24);
     int offset=g.b?j.off[g.b]:0;
     while(p<pe&&id(*p)<end){
        int z=(id(*p)-start)/A;
        Vec f{};
        do{f.x[id(*p)%A]=val(*p);++p;}while(p<pe&&id(*p)<start+(z+1)*A);
        Vec* r=buf.data()+z*width+offset;
        for(Ptr v=g.v;v<g.ve;v=nextp(v))axpy(r+(base(*v)&mask),f,v+1,len(*v));
     }
  }
  U elim=0;
  for(int z=0;z<blocks;z++){
    Vec* r=buf.data()+z*width;
    int i=lo+z*A;
    memset(live.data(),0,old);
    for(auto it=j.stripes.rbegin();it!=j.stripes.rend();++it){
      Vec* w=r+it->lo;
      for(auto [p,col,h]:it->lower){
        if(live[h])axpy(w,r[col],p+1,len(*p));
      }
      for(int k=it->hi-1;k>=it->lo;--k){
        U nz=0;for(auto c:r[k].x)nz|=c;if(!nz)continue;
        int h=j.piv[k];
        if(h<0){
          for(int l=0;l<A;l++){int c=r[k].x[l]%P;if(c)j.rem[i+l].push_back({k,c});}
          continue;
        }
        int active=0;
        for(int l=0;l<A;l++){
          int c=r[k].x[l]%P;
          r[h].x[l]+=c;r[k].x[l]=c?P-c:0;
          active+=c!=0;
        }
        if(!active)continue;
        live[h]=1;
        auto p=j.diag[h];
        elim+=U(active)*j.nnz[h];
        // Omit the unit pivot itself: this slot now holds -c.
        axpy(w,r[k],p+1,len(*p)-1);
      }
    }
    for(int h=0;h<old;h++){
      U nz=0;for(auto c:r[h].x)nz|=c;if(!nz)continue;
      for(int l=0;l<A;l++){int c=r[h].x[l]%P;if(c)j.out[i+l].push_back({h,c});}
    }
  }
  return elim;
}
// Only residuals with zeros in all old pivot coordinates reach this
// step. Each (a,o) job owns one distinct destination, B[d-a,total-o-grade(a)].
#ifdef FOREST
// A short row chosen as a pivot tends to introduce fewer new entries.
// Keep the original row index for its partner, including on split CUDA jobs.
vector<int> orderedRows(const Job& j){
  vector<int> order;
  auto weight=[&](int i){
    return j.rem[i].size()+(j.packed.empty()?0:j.packed[i].nrem);
  };
  for(int i=0;i<j.n;i++)if(weight(i))order.push_back(i);
  stable_sort(order.begin(),order.end(),[&](int i,int k){return weight(i)<weight(k);});
  return order;
}
#endif
#ifdef GPU
// Compress the surviving support of a job after eliminating the old pivots.
// Any fresh row is a linear combination of these inputs. Columns outside
// their union remain zero. Use short dense runs inside the compact space.
struct Fresh{
 struct Run{int pos,from,count;};
 vector<int> coef;
 vector<Run> runs;
 int nnz=0;
 void push(int i,int y){
    ++nnz;
    if(runs.empty()||i+5<runs.back().pos)
       runs.push_back({i,int(coef.size()),0});
    auto& r=runs.back();
    int gap=r.pos-i;
    for(int k=0;k<gap;k++)coef.push_back(0);
    coef.push_back(y);
    r.pos=i-1;r.count+=gap+1;
 }
 void seal(){
    reverse(coef.begin(),coef.end());
    for(auto& r:runs){r.pos++;r.from=int(coef.size())-r.from-r.count;}
 }
 void apply(U* __restrict__ w,W f)const{
    auto factor=_mm256_set1_epi64x(f);
    for(auto r:runs){
      U* dst=w+r.pos;
      const int* src=coef.data()+r.from;
      int a=0;
      for(;a+4<=r.count;a+=4){
        auto x=_mm256_cvtepu32_epi64(_mm_loadu_si128((const __m128i*)(src+a)));
        auto y=_mm256_loadu_si256((const __m256i*)(dst+a));
        _mm256_storeu_si256((__m256i*)(dst+a),_mm256_add_epi64(y,_mm256_mul_epu32(factor,x)));
      }
      for(;a<r.count;a++)dst[a]+=U(f)*src[a];
    }
 }
};
void compact(Job& j){
  int old=j.old;
  auto& map=j.piv;
  // Only called with successfully packed GPU results.
  for(auto r:j.packed)if(r.nrem){
    auto p=r.direct+r.words;
    for(int k=0;k<r.nrem;k++){
       int a=p[k*2];if(map[a]>=0)abort();
       map[a]=-2;
    }
  }
  vector<int> key;
  for(int b=0;b<=j.m;b++)for(int i=j.off[b];i<j.off[b+1];i++)if(map[i]==-2){
    map[i]=key.size();
    key.push_back((b<<sh)+(i-j.off[b]));
  }
  vector<int> piv(key.size(),-1);
  vector<Fresh> fresh;
  vector<U> buf(key.size());
#ifdef FOREST
  for(int i:orderedRows(j)){
#else
  for(int i=0;i<j.n;i++){
#endif
    auto r=j.packed[i];if(!r.nrem)continue;
    auto p=r.direct+r.words;
    auto& out=j.out[i];
    int maxk=map[p[0]];
    fill(buf.begin(),buf.begin()+maxk+1,0);
    for(int k=0;k<r.nrem;k++)buf[map[p[2*k]]]=p[2*k+1];
    for(int k=maxk;k>=0;k--){
       if(!buf[k])continue;
       int c=buf[k]%P;
       if(!c)continue;
       int h=piv[k];
       if(h<0){
          h=piv[k]=fresh.size();
          auto& v=fresh.emplace_back();
          int s=inv(c); V newrow;
          for(int y=k;y>=0;y--)if(buf[y]){
            int l=buf[y]%P;
            if(l){
              int a=mul(l,s);
              newrow.push_back({key[y],a});
              v.push(y,a);
            }
          }
          v.seal();
          reverse(newrow.begin(),newrow.end());
          j.dst->insert(move(newrow));
          out.push_back({old+h,c});break;
       }
       j.elim+=fresh[h].nnz;
       fresh[h].apply(buf.data(),P-c);
       out.push_back({old+h,c});
    }
    sort(out.begin(),out.end(),[](Item a,Item b){return a.k<b.k;});
  }
}
#endif
void finish(int d,Job& j){
#ifdef FOREST
  // All words of Y have head a. If the first and last keys of X also
  // have head a, every product dies on equality. Omit the whole partner
  // before it can add pivots. A row containing epsilon cannot pass this test.
  auto& space=B[d][j.o];
  for(int i=0;i<j.n;i++)if((space.pivot[i]>>sh)==j.a && int(space.R[i][0]>>sh)==j.a){
    j.out[i].clear();
    j.rem[i].clear();
    if(!j.packed.empty())j.packed[i]={};
  }
#endif
#ifdef GPU
  if(j.pages.empty()&&!j.packed.empty()&&j.n>=256){
    U total=0;for(auto r:j.packed)total+=r.nrem;
    if(!total)return;
    if(total>=4000){compact(j);return;}
  }
#endif
  int m=d-j.a;
  auto& dst=*j.dst;int old=j.old,width=j.width;auto off=j.off;
  vector<U> buf(width);
  vector<V> fresh;
  auto& piv=j.piv;
#ifdef FOREST
  for(int i:orderedRows(j)){
#else
  for(int i=0;i<j.n;i++){
#endif
    auto& v=j.rem[i];
    Job::Received r;
    if(!j.packed.empty())r=j.packed[i];
    if(v.empty()&&!r.nrem)continue;
    auto& out=j.out[i];
    auto raw=r.nrem?r.direct+r.words:nullptr;
    int maxk=r.nrem?int(raw[0]):v.front().k;
    fill(buf.begin()+old,buf.begin()+maxk+1,0);
    if(raw){
      for(int l=0;l<r.nrem;l++)buf[raw[2*l]]=raw[2*l+1];
    }else for(auto [k,c]:v)buf[k]=c;
    int b=m;
    int cnt=out.size();
    for(int k=maxk;k>=old;k--){
      if(!buf[k])continue;
      int c=buf[k]%P;
      if(!c)continue;
      int h=piv[k];
      if(h<0){
        int s=inv(c);V newrow; V local;
        for(int y=k;y>=old;--y)if(buf[y]){
          int l=buf[y]%P;
          if(l){
            while(y<off[b])--b;
            int f=mul(s,l);
            newrow.push_back({(b<<sh)|(y-off[b]),f});
            local.push_back({y,f});
          }
        }
        reverse(newrow.begin(),newrow.end());
        h=piv[k]=dst.size();dst.insert(move(newrow));
        fresh.push_back(move(local));out.push_back({h,c});
        break;
      }
      if(h<old){fprintf(stderr,"old pivot failure d %d a %d o %d old %d i %d k %d h %d maxk %d nrem %d\n",d,j.a,j.o,old,i,k,h,maxk,r.nrem);abort();}
      auto& q=fresh[h-old];j.elim+=q.size();
      U f=P-c;
      for(auto [x,y]:q)buf[x]+=f*y;
      out.push_back({h,c});
    }
    sort(out.begin()+cnt,out.end(),[](Item a,Item b){return a.k<b.k;});
    V().swap(v);
  }
}
vector<int> limits[3];
void complete(int d,Job& j){
#ifdef GPU
    if(j.cpu)for(int i=0;i<j.n;i+=TILE){
      auto& pg=j.pages[i/L];if(pg.cost)j.oldwork+=run({&j,i,min(j.n,i+TILE),pg.cost});
    }
#endif
    finish(d,j);
    vector<Stripe>().swap(j.stripes);
    auto& idx=src[d][j.o].y[j.a].off;
    idx.resize(j.n);j.slabs.resize(j.a+1);
    size_t cnt[M]={};
    if(j.packed.empty())j.packed.resize(j.n);
    for(int i=0;i<j.n;i++){
      int life=min(limits[j.o][i],j.a);
      if(!life)continue;
      cnt[life]+=packedWords(j.out[i])+j.packed[i].words;
    }
    for(int h=1;h<=j.a;h++)j.slabs[h].reserve(cnt[h]);
    for(int i=0;i<j.n;i++){
      int life=min(limits[j.o][i],j.a);
      if(!life)continue;
      auto& v=j.slabs[life];
      auto pos=v.size();
      auto r=j.packed[i];
      if(r.words)v.insert(v.end(),r.direct,r.direct+r.words);
      pack(v,j.out[i],j.a);
      if(v.size()!=pos){
        idx[i]={v.data()+pos,int(v.size()-pos),life};
        src[d][j.o].y[j.a].words+=v.size()-pos;
      }
    }
    vector<V>().swap(j.out);j.buffers.clear();
  }

#ifdef GPU
// One submitter, the other threads drain CPU jobs and completed GPU results.
// A worker owns each destination. A pinned buffer can be reused only
// after its direct coefficients have reached their lifetime slabs.
struct Queue {
 mutex mu; condition_variable cv;
 vector<W*> available;unordered_map<W*,int> users;
 void borrow(W* p,int n){lock_guard lk(mu);users[p]=n;}
 deque<Job*> jobs;
 int d;
 bool stop=false;
 void ready(Job& j){
    if(omp_get_num_threads()==1){complete(d,j);if(j.loan&&!--users[j.loan])available.push_back(j.loan);return;}
    {lock_guard lk(mu);jobs.push_front(&j);}
    cv.notify_one();
 }
 W* take(){
    unique_lock lk(mu);
    cv.wait(lk,[&]{return !available.empty();});
    auto p=available.back();available.pop_back();return p;
 }
 void worker(){
    unique_lock lk(mu);
    while(true){
       cv.wait(lk,[&]{return stop||!jobs.empty();});
       if(jobs.empty())return;
       Job& j=*jobs.front();jobs.pop_front();
       lk.unlock();complete(d,j);lk.lock();
       if(j.loan&&!--users[j.loan]){available.push_back(j.loan);cv.notify_all();}
    }
 }
} tasks;
#define GPU_HEADER
#include "gpu.cu"
namespace offload{
using gpu::MAXPAGES;using gpu::LINES;
U line=LINES,maxLines=0,maxNew=0,flushed=0,retries=0;
W *host,*spare;
U serial=MAXPAGES,load=0,hits=0,splits=0,submits=0,fallback=0,io=0,ops=0;
double packing=0,device=0,readback=0;
void init(){host=gpu::init();spare=gpu::other();tasks.available={spare,gpu::extra(),gpu::extra()};spare=nullptr;}
struct Spill{};
using Jobs=vector<Job*>;
struct Pending{Jobs jobs;int lo,hi,n,old;};
Pending last;
U resubmits=0;
U collect(bool* divide=nullptr){
 if(last.jobs.empty())return 0;
 auto [jobs,lo,hi,n,old]=move(last);
 last.jobs.clear();
 double t=omp_get_wtime();
 int size=gpu::done(spare);
 double t1=omp_get_wtime();device+=t1-t;
 if(size<0){
   if(divide){
     *divide=true;
     cerr<<"retry output n="<<n<<" old="<<old<<" residuals="<<spare[1]<<" words="<<spare[0]<<"\n";
     return 0;
   }
   cerr<<"GPU output fallback n="<<n<<" rows="<<lo<<".."<<hi<<" old="<<old<<" residuals="<<spare[1]<<" words="<<spare[0]<<"\n";
   U sum=0;fallback++;
   for(auto p:jobs){
     prepare(*p);
     for(int i=lo;i<hi;i+=TILE)sum+=run({p,i,min(hi,i+TILE),0});
     if(hi==p->n)tasks.ready(*p);
   }
   return sum;
 }
 io+=size;
 int m=n*jobs.size();
 if(spare[5+3*m+old]!=W(old)){cerr<<"diag mismatch old "<<old<<" got "<<spare[5+3*m+old]<<endl;abort();}
 U cnt=0;
 jobs[0]->work+=spare[2+3*m+old]+(U(spare[3+3*m+old])<<32);
 ops+=spare[4+3*m+old];
 int header=6+3*m+old;
 W* dst=spare+header;
 bool loan=hi==jobs[0]->n;
 if(loan)tasks.borrow(spare,jobs.size());
 else{
    assert(jobs.size()==1);
    auto& buf=jobs[0]->buffers;
    buf.emplace_back(spare+header,spare+size);
    dst=buf.back().data();
 }
 int z=0,a=0;
 for(auto p:jobs){
    auto& j=*p;
    for(int i=0;i<j.old;i++)cnt+=U(j.dst->weight[i])*spare[2+3*m+z++];
    if(loan)j.loan=spare;
    for(int i=lo;i<hi;i++){
       auto hdr=spare+2+3*(a+i-lo);
       j.packed[i]={dst+(hdr[0]-header),int(hdr[1]),int(hdr[2])};
    }
    a+=n;
    if(loan)tasks.ready(j);
 }
 if(loan)spare=nullptr;
 readback+=omp_get_wtime()-t1;return cnt;
}
static vector<gpu::Load> loads;
static vector<gpu::Join> joins;
// Cache whole columns, including an index from row to page interval.
// A column can be reused after rows expire: the opposite head needed
// to read such a row no longer exists. A reload skips expired storage.
struct Builder{
 int pos=0;
 U begin=serial,beginLine=line,minSerial=serial,minLine=line;
 int margin,header;
 U* el;
 void flush(){
   if(loads.empty())throw Spill();
   int nd=loads.size();
   memcpy(host+reserve(5*nd),loads.data(),nd*20);
   *el+=collect();
   gpu::upload(host,pos-5*nd,nd);
   io+=pos;load+=nd;flushed++;
   pos=header;loads.clear();
 }
 int lines(int n){
   int r=line%LINES;
   if(r+n>LINES){line+=LINES-r;r=0;}
   line+=n;return r;
 }
 int reserve(int n){
   if(n>=gpu::CAP-pos)throw Spill();
   int at=pos;pos+=n;return at;
 }
 bool cached(Ticket& t){
   if(t.serial+MAXPAGES>=begin+margin/3 && t.line+LINES>=beginLine+margin){
     minSerial=min(minSerial,t.serial);minLine=min(minLine,t.line);
     hits+=(t.end-t.start+MAXPAGES)%MAXPAGES;return true;
   }
   return false;
 }
 int slots(int n){
   if(serial+n>minSerial+MAXPAGES||line>minLine+LINES)throw Spill();
   int at=serial%MAXPAGES;serial+=n;return at;
 }
 void append(int i,Ptr p,int words,int table,bool old){
   if(!words)return;
   if(pos+words+5*loads.size()+5*(words/4)+64>=gpu::CAP)flush();
   int at=reserve(words);
   memcpy(host+at,p,words*4);
   auto end=p+words;
   while(p<end){
     int l=len(*p)+1+T;
     int k=i<<16|((*p&mask)>>8);
     if(old)k|=(*p>>sh)<<8;
     bool diag=old&&p+l==end;
     int a=diag?0:id(p[1])/32,b=diag?7:id(p[l-3])/32;
     int z=lines(b-a+1);
     loads.push_back({at,slots(1),k,table,z-a});
     p+=l;at+=l;
   }
 }
 Ticket column(Column& c,int q){
   auto& t=c.ticket;
   if(!cached(t)){
     int n=c.off.size();
     t.serial=serial;t.line=line;
     t.table=lines((n*2+31)/32);
     t.start=serial%MAXPAGES;
     if(pos+5*loads.size()+64>=gpu::CAP)flush();
     loads.push_back({-1,t.table,n,-1,0});
     for(int i=0;i<n;i++){
       auto a=c.off[i];if(a.life>=q){
          append(i,a.p,a.words,t.table,false);
          t.width=max(t.width,int((loads.back().key&255)*256+id(a.p[a.words-3])+1));
       }
     }
     t.end=serial%MAXPAGES;
   }
   return t;
 }
 void link(int table,Ticket v,int base){
   int count=(v.end-v.start+MAXPAGES)%MAXPAGES;
   for(int i=0;i<count;i+=512)joins.push_back({table,v.start+i,v.start+min(i+512,count),base});
 }
 void old(Space& space,int h,int at){
   auto& groups=space.groups;
   int start=groups.empty()?0:groups.back().end;
   if(space.size()>start)groups.push_back({start,space.size(),{}});
   for(auto& g:groups){
     auto& t=g.ticket;
     if(!cached(t)){
       t.serial=serial;t.line=line;t.start=serial%MAXPAGES;
       for(int i=g.start;i<g.end;i++){
          auto& r=space.R[i];append(i,r.data(),r.size(),-1-h,true);
       }
       t.end=serial%MAXPAGES;
     }
     link(-1-h,t,at);
   }
 }
};
void send(const Jobs& jobs,int start,int end,U& el,bool retry=false){
 auto& top=*jobs[0];
 int n=((min(top.n,L*end)-L*start+31)/32)*32;
 int old=0,headers=0;
 U estimate=0,area=0;
 for(auto j:jobs){
    old+=j->old;headers+=j->m+1;estimate+=j->estimate;
    area+=U(n)*j->width;
    if(area>=INT_MAX)throw Spill();
 }
 if(n*jobs.size()>16384 || U(n)*old>gpu::CAP*15/32 || old>=65536)throw Spill();
 double t=omp_get_wtime();
 vector<gpu::Stripe> list;
 loads.clear();joins.clear();
 Builder b;
 b.margin=retry?LINES:estimate>=5000000000ull?15<<20:estimate>=500000000?4<<20:1<<20;
 b.el=&el;b.header=headers;
 b.reserve(headers);
 int offset=0,map=0,cnt=0;
 gpu::Layout shape{};
 for(auto ptr:jobs){
   auto& j=*ptr;
   auto& h=shape.info[cnt++];
   h.first=list.size();h.old=j.old;h.start=offset;h.letter=j.a;
   for(int k=0;k<j.old;k+=L)list.push_back({offset+k,min(L,j.old-k),0,0,0});
   h.direct=list.size();
   for(auto& v:j.stripes)list.push_back({v.lo,v.hi-v.lo,0,0,0});
   h.end=list.size();
   if(list.size()>gpu::MAXS)throw Spill();
   for(int k=0;k<=j.m;k++)host[map+k]=j.first[k]+h.direct;
   int width[M];
   copy_n(j.dst->maxcol,j.m+1,width);
   b.old(*j.dst,offset,map);
   for(auto [u,v,k,q]:j.refs){
     auto x=b.column(*u,q),y=b.column(*v,q);
     if(k)width[k]=max(width[k],y.width);
     b.link(x.table,y,k?host[map+k]:h.first);
   }
   for(int k=0;k<=j.m;k++){
      for(int u=0;u<j.off[k+1]-j.off[k];u+=L)
        list[host[map+k]+u/L].width=min(L,width[k]-u);
   }
   offset+=j.old;map+=j.m+1;
 }
 if(line>b.minLine+LINES)throw Spill();
 maxLines=max(maxLines,line-b.minLine);maxNew=max(maxNew,line-b.beginLine);
 if(b.pos+5*loads.size()+4*joins.size()+16>=gpu::CAP)b.flush();
 int nd=loads.size(),nj=joins.size();
 if(!nj)throw Spill();
 b.pos=(b.pos+3)&~3;
 int nw=b.pos;
 if(nd)memcpy(host+b.reserve(5*nd),loads.data(),nd*20);
 memcpy(host+b.reserve(4*nj),joins.data(),nj*16);
 io+=b.pos;submits++;load+=nd;
 packing+=omp_get_wtime()-t;
 el+=collect();
 double t1=omp_get_wtime();
 gpu::submit(host,shape,n,old,nw,nd,nj,cnt,list.data(),list.size(),start);
 if(!spare)spare=tasks.take();
 swap(host,spare);
 last={jobs,L*start,min(top.n,L*end),n,old};
 device+=omp_get_wtime()-t1;
}
U solve(const Jobs& jobs,int i,int end){
 U e=0,before=serial;
 auto& j=*jobs[0];
 try{
   try{send(jobs,i,end,e);}
   catch(Spill&){
     if(serial==before||jobs.size()>1)throw;
     serial+=MAXPAGES;line+=LINES;retries++;
     send(jobs,i,end,e,true);
   }
   // A large job can fit the input cache yet exceed the residual buffer.
   // Check it before staging another input, while its cache and both
   // pinned buffers are still current. A failed result commits no rows,
   // loans or counters. Only the last successful slice releases the job.
   if(jobs.size()==1 && end>i+1 && U(j.n)*j.width>gpu::CAP/4){
      bool divide=false;
      e+=collect(&divide);
      if(divide){
        ++resubmits;
        int mid=(i+end)/2;
        e+=solve(jobs,i,mid);
        e+=solve(jobs,mid,end);
      }
   }
 }catch(Spill&){
   if(serial!=before){serial+=MAXPAGES;line+=LINES;}
   if(jobs.size()>1){
     for(auto p:jobs)e+=solve({p},i,end);
   }else if(serial==before&&end>i+1){
      int m=(end+i)/2;splits++;
      e+=solve(jobs,i,m);e+=solve(jobs,m,end);
   }else{
      cerr<<"cache fallback m="<<j.m<<" a="<<j.a<<" n="<<j.n<<" old="<<j.old<<"\n";
      fallback++;e+=collect();prepare(j);
      for(int k=i*L;k<min(j.n,end*L);k+=TILE)e+=run({&j,k,min(j.n,k+TILE),0});
      if(end*L>=j.n)tasks.ready(j);
   }
 }
 return e;
}
U dispatch(const Jobs& q){
 constexpr int fan=gpu::FAN;
 U e=0;
 for(int o=0;o<3;o++){
   Jobs part;
   int old=0,s=0;
   auto flush=[&]{
     if(part.empty())return;
     e+=solve(part,0,(part[0]->n+L-1)/L);
     old=s=0;part.clear();
   };
   for(auto p:q)if(!p->cpu&&p->o==o){
     int n=(p->n+31)&~31,ns=p->stripes.size()+(p->old+255)/256;
     if(part.size()>=fan||(1+part.size())*n>16384||s+ns>gpu::MAXS||old+p->old>=65536||
        U(n)*(old+p->old)>gpu::CAP/4)flush();
     part.push_back(p);old+=p->old;s+=ns;
   }
   flush();
 }
 return e;
}
void report(){
 cerr<<"gpu jobs "<<submits<<" pack "<<packing<<" device "<<device<<" event "<<gpu::seconds<<" read "<<readback<<" words "<<io<<" expanded "<<load<<" hits "<<hits<<" joins "<<ops<<" fallback "<<fallback<<" splits "<<splits<<" flush "<<flushed<<" retry "<<retries<<" resubmits "<<resubmits<<" maxNew "<<maxNew<<" maxLive "<<maxLines<<"\n";
}
}

#endif
double tprep=0,tfinish=0,trun=0;
U sumold=0;
template<class Boundary>
void update(int d){
  double t0=omp_get_wtime();
  Job jobs[Boundary::total+1][M];
  vector<Job*> Q; gather<Boundary>(d,jobs,Q);
  for(int o=0;o<=Boundary::total;o++){
    auto& srcrow=src[d][o];
    srcrow.n=B[d][o].size();
    limits[o]=Source::limits(B[d][o].R,srcrow.n);
    // A pure empty row still needs its partner for forest scoring before activation.
    if constexpr(Boundary::total==0)for(auto& life:limits[o])life=max(life,1);
  }
#ifdef GPU
  tasks.d=d;tasks.stop=false;
  for(auto j:Q){
     if(j->cpu)tasks.jobs.push_back(j);
     else j->packed.resize(j->n);
  }
  double t1=omp_get_wtime();tprep+=t1-t0;
  double t2;
  U el=0;
  #pragma omp parallel if(Q.size()>4)
  {
    if(!omp_get_thread_num()){
      el+=offload::dispatch(Q);
      el+=offload::collect();
      {lock_guard lk(tasks.mu);tasks.stop=true;}
      tasks.cv.notify_all();
      t2=omp_get_wtime();
      if(omp_get_num_threads()==1)tasks.worker();
    }else tasks.worker();
  }
  trun+=t2-t1;tfinish+=omp_get_wtime()-t2;
  for(auto j:Q)el+=j->oldwork;
#else
  vector<Batch> tasks;
  for(auto j:Q)for(int i=0;i<j->n;i+=TILE){
    auto &pg=j->pages[i/L];
    if(pg.cost)tasks.push_back({j,i,min(i+TILE,j->n),pg.cost});
  }
  sort(tasks.begin(),tasks.end(),[](auto x,auto y){return x.cost>y.cost;});
  double t1=omp_get_wtime();tprep+=t1-t0;
  U el=0;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:el) if(tasks.size()>12)
  for(int k=0;k<(int)tasks.size();k++)el+=run(tasks[k]);
  double t2=omp_get_wtime();trun+=t2-t1;
  #pragma omp parallel for schedule(dynamic,1) if(Q.size()>8)
  for(int k=0;k<(int)Q.size();k++)complete(d,*Q[k]);
  tfinish+=omp_get_wtime()-t2;
#endif
  for(auto j:Q){
    work+=j->work;elim+=j->elim;
    for(auto& p:j->pages)scan+=p.ops.size();
  }
  sumold+=el;elim+=el;
  for(auto j:Q)for(int h=1;h<=j->a;h++)if(!j->slabs[h].empty())
      src[d][j->o].y[h].slabs.push_back(move(j->slabs[h]));
}
template<class Boundary>
void activate(int d){
  #pragma omp parallel for schedule(dynamic,1) if(d>12 && Boundary::total>0)
  for(int o=0;o<=Boundary::total;o++){
    auto& s=src[d][o];
    if(d==N){
      s.n=E[d][o].size();
      if(!s.n)continue;
      auto lim=Source::limits(B[d][o].R,s.n);
      s.load(s.x,B[d][o].R,Source::limits(E[d][o],s.n));
      s.load(s.y,E[d][o],lim);
    }else{
      vector<int> lim(s.n);
      for(int h=1;h<=d;h++)if(!s.y[h].off.empty()){
        auto& v=s.y[h].off;
        for(int i=0;i<s.n;i++)if(v[i].words)lim[i]=h;
      }
      s.load(s.x,B[d][o].R,lim);
    }
  }
  #pragma omp parallel for schedule(static) if(N-d>12)
  for(int m=d+1;m<=N;m++)for(auto& s:src[m]){
    s.x[m-d].clear();s.y[m-d].clear();
  }
}
int one(int d,Slice v){
  int a=0;
  if(!v.words)return 0;
  for(Ptr p=v.p;p<v.p+v.words;p=nextp(p)){
    if(*p>>sh>1)break;
    if(*p>>sh==1)for(int j=1;j<=len(*p);j++){
      auto& t=B[d-1][0].R[(base(*p)&mask)+id(p[j])];
      if(t[0]>>sh==0)a=add(a,mul(val(t[1]),val(p[j])));
    }
  }
  return a;
}
double epoch;
void report(int n){
  int best=0,bt=0,bo=0;U count=0;
  for(int d=0;d<=n;d++)for(int o=0;o<=2;o++){
    int s=B[d][o].size();
    count+=s;if(s>best)best=s,bt=d,bo=o;

  }
  rusage u;getrusage(RUSAGE_SELF,&u);
  cerr<<"N="<<n<<" B="<<best<<" ("<<bt<<","<<bo<<") rows="<<count<<" terms="<<work<<" elim="<<elim<<" blocks="<<scan<<" time="<<omp_get_wtime()-epoch<<" KiB="<<u.ru_maxrss<<"\n";
}
void Paths::seed() const{
  if(endpoint){
    // Unrestricted words starting in A and ending in a cut. E + transpose
    // doubles the count. With U = even*, V = even* (1), the seeds are
    // U x (1)V and V x (1)U; B[d][0] row 1 is the literal empty word.
    for(int d=0;d<=N;d++){
      V even={{0,1}},end;
      if(d>=1)end.push_back({(1<<sh)|(d>=3?1:0),1});
      for(int x=2;x<=d;x+=2){
        even.push_back({x<<sh,1});
        if(x<d)end.push_back({x<<sh,1});
      }
      B[d][0].insert(move(even)); if(d>=2)B[d][0].insert(V{{0,1}});
      if(!end.empty())B[d][1].insert(move(end));
    }
    for(int o:{0,1})if(o||N>1){Row y;pack(y,V{{1<<sh,1}});E[N][o].push_back(move(y));}
  }else{
    // Row zero of each nonempty space sums all words of its type.
    // Start with 0+2 odd parts (symmetrized) and 1+1 (half weight).
    for(int d=0;d<=N;d++)for(int o=0;o<=min(2,d);o++){
      V z;if(!o)z.push_back({0,1});
      for(int x=1;x<=d;x++)if(o>=x%2&&B[d-x][o-x%2].size())z.push_back({x<<sh,1});
      B[d][o].insert(move(z));
    }
    for(int a:{0,1})if(B[N][2-a].size() && (parity<0||a==parity)){
      Row y=B[N][2-a].R[0];
      if(a==1)for(size_t k=1;k<y.size();k+=2+T)y[k]=(P+1)/2;
      E[N][a].push_back(move(y));
    }
  }
}
void Paths::score(int d) const{
  // Equal heads are dead except for the exact pair ((1),(1)).
  // Every reduction subtracted the same amount from the two sums.
  int ans=0;
  auto& idx=src[d][1].y[1].off;
  auto slice=[](const Row& r){return Slice{r.data(),int(r.size())};};
  int n=d==N?E[d][1].size():idx.size();
  for(int i=0;i<n;i++){
    auto y=d==N?slice(E[d][1][i]):idx[i];
    if(y.words)ans=add(ans,mul(one(d,slice(B[d][1].R[i])),one(d,y)));
  }
  cout<<N-d+1<<" "<<(endpoint?ans:add(ans,ans))<<"\n";
}

void Forests::seed() const{
  // Row zero includes the empty word. Half weight cancels the transpose.
  for(int d=0;d<=N;d++){
    V all;
    for(int h=0;h<=d;h++)all.push_back({h<<sh,1});
    B[d][0].insert(move(all));
  }
  V half;
  for(int h=0;h<=N;h++)half.push_back({h<<sh,(P+1)/2});
  pack(E[N][0].emplace_back(),half);
}

int emptyWeight(const Row& row){
  return !row.empty() && !(row[0]>>sh) ? val(row[1]) : 0;
}

// Peeling a leading 1 reduces both d and the remaining tail weight by one.
// The output rank stays fixed. Histories meeting at a suffix id therefore
// need only the parity of the number of singletons already peeled.
void Forests::score(int d){
  vector<Weights> next(B[d-1][0].size());
  auto extend=[&](Slice slice,Weights weight){
    for(Ptr p=slice.p;p<slice.p+slice.words;p=nextp(p)){
      int head=*p>>sh;
      if(head>3)break;
      if(!head)continue;
      for(int j=1;j<=len(*p);j++){
        int i=(base(*p)&mask)+id(p[j]),c=val(p[j]);
        if(head==1){
          next[i].even=add(next[i].even,mul(weight.odd,c));
          next[i].odd=add(next[i].odd,mul(weight.even,c));
        }else{
          // A final 2 needs an odd prefix, a final 3 an even one.
          // In both cases the total deficit is odd and at least three.
          int scale=head==2?weight.odd:weight.even;
          if(scale){
            int& count=freeLast[N-d+head];
            count=add(count,mul(mul(scale,c),emptyWeight(B[d-head][0].R[i])));
          }
        }
      }
    }
  };
  const auto& rows=B[d][0].R;
  if(d==N)pending.push_back({1,0});
  for(size_t i=0;i<pending.size();i++)if(pending[i].even||pending[i].odd)
    extend({rows[i].data(),int(rows[i].size())},pending[i]);
  // New tails start with even prefix parity. A bare 2 cannot score.
  if(d<N)for(int head:{1,3}){
    const auto& column=src[d][0].y[head].off;
    for(size_t i=0;i<column.size();i++)if(column[i].words){
      int c=emptyWeight(rows[i]);
      if(c)extend(column[i],{c,0});
    }
  }
  Weights pinned;
  for(size_t i=0;i<next.size();i++){
    int c=emptyWeight(B[d-1][0].R[i]);
    if(c){
      pinned.even=add(pinned.even,mul(next[i].even,c));
      pinned.odd=add(pinned.odd,mul(next[i].odd,c));
    }
  }
  pending.swap(next);
  int r=N-d+1;
  cout<<r<<" "<<mul(2,pinned.even)<<" "<<mul(2,pinned.odd)<<" "<<mul(2,freeLast[r])<<"\n";
}

template<class Boundary>
void solve(Boundary boundary){
  boundary.seed();
#ifdef GPU
  offload::init();
#endif
  for(int d=N;d>=1;--d){
    if(d<N)update<Boundary>(d);
    boundary.score(d);
    activate<Boundary>(d);
  }
#ifdef GPU
  offload::report();
#endif
  cerr<<"prep "<<tprep<<" run "<<trun<<" finish "<<tfinish<<" old "<<sumold<<" new "<<elim-sumold<<"\n";
  report(N);
#ifdef FOREST
  if(scratch)cerr<<"peak scratch KiB="<<peakMapped/1024<<"\n";
#endif
}
int main(int argc,char**argv){
  epoch=omp_get_wtime();
  string mode=argc==3?argv[2]:"";
  if(argc<2 || argc>3 || (N=atoi(argv[1]))<1 || N>200 ||
     (!mode.empty() && mode!="endpoint" && mode!="forest")){
    cerr<<"Usage: solver N [endpoint|forest], 1 <= N <= 200\n";return 1;
  }
  const char* filter=getenv("PARITY");
  if(filter && (!mode.empty() || (string(filter)!="0" && string(filter)!="1")))return 2;
#ifdef FOREST
  if(mode!="forest"){cerr<<"This build only accepts forest mode\n";return 2;}
  solve(Forests{});
#else
  if(mode=="forest")solve(Forests{});
  else solve(Paths{mode=="endpoint",filter?atoi(filter):-1});
#endif
}

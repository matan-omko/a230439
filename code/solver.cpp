// Symmetric two-composition DP. Both kernels store a tensor E+transpose(E).
// Paths grade suffixes by weight budget and odd count. Forests share
// suffixes across degrees of the series in Section 07 of the paper.
#ifdef FOREST
#include <algorithm>
#include <climits>
#include <iostream>
#include <vector>
#else
#include<bits/stdc++.h>
#endif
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
struct Item{int k,v;};
using V=vector<Item>;
#ifdef FOREST
#define GPU_HEADER
#include "gpu.cu"
namespace forest {
// Head zero stands for a sum over all positive heads. Only the unrestricted
// series (id 0) contains epsilon, with coefficient one at degree zero.
constexpr int stride=1<<16;
int head(int k){return k>>16;}
int indexOf(int k){return k&65535;}

// Stable 32-bit positions for both kernels. Never split a block across pages.
struct Archive {
  const char* directory=getenv("FOREST_SCRATCH");
  vector<Page*> pages;
  vector<int> ends;
  int used=pageSize;
  static constexpr size_t bytes=sizeof(Page);
  Page* allocate(){
    if(!directory)return new Page;
    int fd=open(directory,O_TMPFILE|O_RDWR|O_CLOEXEC,0600);
    if(fd<0){perror(directory);exit(1);}
    int error=posix_fallocate(fd,0,bytes);
    if(error){errno=error;perror(directory);exit(1);}
    void* p=mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);
    close(fd);
    if(p==MAP_FAILED){perror("mmap");exit(1);}
    return static_cast<Page*>(p);
  }
  ~Archive(){
    for(auto p:pages){
      if(directory)munmap(p,bytes);
      else delete p;
    }
  }
  uint32_t store(const V& v){
    if(v.size()>pageSize)abort();
    if(used+v.size()>pageSize){
      if(pages.size()>=(1u<<(32-pageBits)))abort();
      pages.push_back(allocate());ends.push_back(0);used=0;
    }
    uint32_t start=(pages.size()-1)*pageSize+used;
    auto page=pages.back();
    for(auto [k,c]:v){
      page->word[used]=(uint32_t(k)<<24)|c;
      page->high[used++]=uint8_t(k>>8);
    }
    ends.back()=used;
    return start;
  }
#ifdef GPU
  void publish(){
    static size_t page=0;
    static int start=0;
    while(page<pages.size()){
      int end=ends[page];
      if(start<end)upload(page,start,pages[page],end-start);
      if(page+1==pages.size())break;
      ++page;start=0;
    }
  }
#endif
} archive;
vector<int> minimum;
struct Block {
  V v;
  uint32_t start=0;
  vector<int> off;
  void seal(){
    if(v.empty())return;
    int h=head(v.back().k);
    off.resize(h+2);
    int i=0;
    for(int a=0;a<=h;a++){
      off[a]=i;
      while(i<int(v.size())&&head(v[i].k)==a)i++;
    }
    off[h+1]=i;
    start=archive.store(v);
    V().swap(v);
  }
  int maxHead()const{return int(off.size())-2;}
  View view(Plan& plan)const{
    int i=plan.offsets.size();
    plan.offsets.insert(plan.offsets.end(),off.begin(),off.end());
    return {start,i,maxHead()};
  }
  template<class F> void visit(int limit,F f)const{
    if(off.empty())return;
    const Page* data=archive.pages[start>>pageBits];
    for(int h=0;h<=min(maxHead(),limit);h++)
      for(int i=off[h];i<off[h+1];i++){
        int pos=(start&(pageSize-1))+i;
        f(h,data->id(pos),data->value(pos));
      }
  }
};
// Slot r of row p stores C_p[r] in x, Y_p[birth+r] in y, and
// -L_{*,p}[birth+r] in subtract for r>0. The latter is transposed.
struct Coefficient {
  Block x,y,subtract;
};
struct Series {
  // The owner (i,a) defines C_p. Other multipliers at the birth
  // degree are negated in links, to apply as each C_p[r] becomes known.
  int birth,owner,pivot,scale;
  vector<Coefficient> coeff;
  V links;
  Series(int t,int k,int col,int f):birth(t),owner(k),pivot(col),scale(f),coeff(N-t){}
};
vector<Series> rows;
U terms,elim,products,storage;
#ifdef GPU
double deviceSeconds;
#endif

struct Product {Slice x,y;int b;};
struct Layer {
  int t,n,d,top,largest;
  vector<int> owners;
  vector<Range> spans;
  vector<Cell> packed;
  vector<V> links;
  vector<U> buf,liveCols;
  vector<Item> pivots;
  Plan plan;
  vector<Product> ops[M];
  Layer(int t):t(t),n(rows.size()),d(N-t),top(min(t,d)),owners((top+1)*n){
    // Unknown coefficient r has cost at least r+1. Child bounds from
    // earlier iterations remain valid even for mutually recursive series.
    minimum.resize(n,1);minimum[0]=0;
    for(int p=1;p<n;p++){
      auto& s=rows[p];int w=t-s.birth+1;
      for(int r=0;r<t-s.birth&&r<w;r++)
        s.coeff[r].x.visit(w-r-1,[&](int b,int j,int){w=min(w,r+b+minimum[j]);});
      minimum[p]=w;
      if(head(s.owner)<=top)owners[pos(s.owner)]=p;
    }
    largest=*max_element(minimum.begin(),minimum.end());
    spans.resize(owners.size());
    links.resize(owners.size());
    buf.resize(width(0));
    liveCols.resize((buf.size()+63)/64);
    for(auto& s:rows)record(s.pivot);
  }
  int pos(int key)const{return head(key)*n+indexOf(key);}
  int cap(int a)const{return d-max(1,a);}
  bool live(int key)const{return head(key)<=top&&minimum[indexOf(key)]<=d;}
  int width(int a)const{return n*(1+min(t,cap(a)));}
  void gather(){
    for(int p=0;p<n;p++){
      auto& s=rows[p];
      int base=plan.xs.size();
      for(int u=s.birth;u<t;u++){
        auto& c=s.coeff[u-s.birth];
        plan.xs.push_back(c.x.view(plan));
        if(c.subtract.maxHead()>=0||c.y.maxHead()>=0)
          plan.tasks.push_back({c.y.view(plan),c.subtract.view(plan),base,t-u,p==0,u==0});
      }
    }
  }
  void trim(Slice& s,int limit){
    if(limit>=largest)return;
    auto page=archive.pages[s.start>>pageBits];
    int pos=s.start&(pageSize-1);
    while(s.size&&minimum[page->id(pos+s.size-1)]>limit)s.size--;
  }
  void outer(int a,int b,Slice x,Slice y,bool sub){
    if(!y.size||a>top||b>cap(a))return;
    trim(x,d);trim(y,cap(a)-b);
    if(!x.size||!y.size)return;
    (sub?elim:terms)+=U(x.size)*y.size;
    ops[a].push_back({x,y,b});
    products++;
  }
  void compute(){
#ifdef GPU
    // Small passes do not amortize CUDA startup. Once warm, the
    // crossover for a single degree is around the sixteenth.
    if(N>=48&&t>=16){
      archive.publish();
      Work w=contract(plan,minimum.data(),n,t,d,spans.data(),packed);
      terms+=w.terms;elim+=w.elim;products+=w.products;
      deviceSeconds+=w.milliseconds/1000;
      return;
    }
#endif
    for(auto& task:plan.tasks)
      for(int k=0;k<=max(task.degree,task.subtract.last);k++)
        task.run(*this,plan.xs.data(),plan.offsets.data(),k,d);
    vector<vector<Cell>> results(top+1);
    #pragma omp parallel for schedule(dynamic,1) if(t>=30)
    for(int a=0;a<=top;a++){
      int cols=width(a);
      vector<U> sums(size_t(n)*cols);
      U count=0;
      for(auto [l,r,b]:ops[a]){
        auto [left,height]=l;
        auto [right,len]=r;
        auto x=archive.pages[left>>pageBits],y=archive.pages[right>>pageBits];
        int lo=left&(pageSize-1),ro=right&(pageSize-1);
        if(count++>=safe){
          for(U& entry:sums)entry%=P;
          count=1;
        }
        for(int i=0;i<height;i++){
          U c=x->value(lo+i);
          U* dst=sums.data()+size_t(x->id(lo+i))*cols+b*n;
          for(int j=ro;j<ro+len;j++)dst[y->id(j)]+=c*y->value(j);
        }
      }
      auto& v=results[a];
      for(int i=0;i<n;i++){
        int start=v.size();
        for(int j=0;j<cols;j++){
          int c=sums[size_t(i)*cols+j]%P;
          if(c)v.push_back({j,c});
        }
        spans[a*n+i]={start,int(v.size())-start};
      }
    }
    for(int a=0;a<=top;a++){
      for(int i=0;i<n;i++)spans[a*n+i].start+=packed.size();
      packed.insert(packed.end(),results[a].begin(),results[a].end());
    }
  }
  void record(int key){
    pivots.push_back({pos(key),head(key)+minimum[indexOf(key)]});
  }
  void update(int col,U value){
    buf[col]+=value;
    liveCols[col/64]|=1ULL<<(col%64);
  }
  void subtract(int limit,int f,const Block& x){
    x.visit(limit,[&](int b,int j,int c){update(b*n+j,U(f)*c);elim++;});
  }
  void process(int key,int stop){
    int a=head(key),i=indexOf(key),m=cap(a);
    auto [base,len]=spans[pos(key)];
    auto& prior=links[pos(key)];
    if(!len&&prior.empty())return;
    for(int k=base;k<base+len;k++)update(packed[k].pos,packed[k].value);
    for(auto [p,f]:prior)subtract(m,f,rows[p].coeff[t-rows[p].birth].x);
    V x;
    auto& y=rows[i].coeff[t-rows[i].birth].y.v;
    // Each coordinate receives at most one product per prior pivot.
    for(int p=1;p<stop;p++){
      auto [col,cost]=pivots[p];
      if(cost>m||!buf[col])continue;
      int c=buf[col]%P;
      if(!c)continue;
      auto& s=rows[p];
      subtract(m,P-c,s.coeff[0].x);
      if(p<n){
        s.coeff[t-s.birth].subtract.v.push_back({key,P-c});
        update(p,c);
      }else{
        s.links.push_back({key,P-c});
        y.push_back({a*stride+p,c});
      }
    }
    // Scan and clear just the touched coordinates, in column order.
    for(int k=0;k*64<width(a);k++){
      for(U bits=liveCols[k];bits;bits&=bits-1){
        int col=64*k+__builtin_ctzll(bits);
        int c=buf[col]%P;
        buf[col]=0;
        if(!c)continue;
        int b=col/n,j=col%n;
        if(b+minimum[j]>m)continue;
        if(b)x.push_back({b*stride+j,c});
        else y.push_back({a*stride+j,c});
      }
      liveCols[k]=0;
    }
    if(stop<n||!x.empty()){
      if(stop>=n){
        auto cost=[](Item u){return head(u.k)+minimum[indexOf(u.k)];};
        Item pivot=x.back();
        for(auto u:x)if(cost(u)<cost(pivot))pivot=u;
        if(stop+1>=stride||4*U(stop+1)>=safe)abort();
        y.push_back({a*stride+stop,pivot.v});
        record(pivot.k);
        rows.emplace_back(t,key,pivot.k,inv(pivot.v));
      }
      auto& s=rows[stop];
      for(auto& u:x)u.v=mul(u.v,s.scale);
      auto& series=s.coeff[t-s.birth].x;
      series.v=move(x);
      storage+=series.v.size();
      series.seal();
    }
  }
  void finish(){
    // Leading coefficients of the same degree form a triangular system.
    for(int p=1;p<n;p++){
      auto& s=rows[p];
      if(live(s.owner))process(s.owner,p);
      for(auto [key,f]:s.links)if(live(key))
        links[pos(key)].push_back({p,f});
    }
    for(int a=0;a<=top;a++)for(int i=0;i<n;i++)
      if(minimum[i]<=d&&!owners[a*n+i])process(a*stride+i,rows.size());
    for(auto& s:rows){
      auto& c=s.coeff[t-s.birth];
      for(Block* b:{&c.y,&c.subtract}){
        auto less=[](auto l,auto r){return l.k<r.k;};
        if(!is_sorted(b->v.begin(),b->v.end(),less))sort(b->v.begin(),b->v.end(),less);
        storage+=b->v.size();b->seal();
      }
    }
  }
};
void score(){
  // Channels are pinned even/odd, then free-last even/odd. Keep suffix
  // ids contiguous for each remaining weight, as in the archive slices.
  struct Counts {unsigned v[4]={};};
  vector<vector<Counts>> tail(N+1,vector<Counts>(rows.size()));
  for(int r=0;r<=N;r++){
    tail[r][0].v[r%2]=1;
    if(r>=2)tail[r][0].v[2+r%2]=1+(r>=3);
  }
  for(int r=1;r<=N;r++){
    for(int i=0;i<int(rows.size())&&rows[i].birth+r<=N;i++){
      U sums[4]={},count=0;
      for(int k=0;k<r;k++){
        const auto& c=rows[i].coeff[k];
        const Block& block=i?c.x:c.y;
        if(block.off.empty())continue;
        // A singleton flips parity. Head zero includes a singleton
        // and also each possible last letter, 2 or 3, exactly once.
        int left=r-k;
        const auto& prev=tail[left-1];
        int len=block.off[min(1,block.maxHead())+1];
        if(count+len+2>=safe){
          for(auto& s:sums)s%=P;
          count=0;
        }
        count+=len+2;
        block.visit(1,[&](int,int j,U f){
          for(int h=0;h<4;h++)sums[h^1]+=f*prev[j].v[h];
        });
        if(left==2||left==3){
          auto page=archive.pages[block.start>>pageBits];
          for(int h:{0,left})if(h<=block.maxHead()&&block.off[h]<block.off[h+1]){
            int at=(block.start&(pageSize-1))+block.off[h];
            if(!page->id(at))sums[2+left%2]+=page->value(at);
          }
        }
      }
      if(i)for(int h=0;h<4;h++)tail[r][i].v[h]=sums[h]%P;
      else cout<<r<<" "<<mul(2,sums[0]%P)<<" "<<mul(2,sums[1]%P)<<" "<<mul(2,sums[3]%P)<<"\n";
    }
  }
}
void solve(){
  double start=omp_get_wtime(),g=0,c=0,f=0;
  rows.emplace_back(0,0,0,1);
  for(auto b:{&rows[0].coeff[0].x,&rows[0].coeff[0].y}){
    b->v.push_back({0,1});b->seal();
  }
  for(int t=1;t<N;t++){
    double tm=omp_get_wtime();
    Layer l(t);l.gather();g+=omp_get_wtime()-tm;
    tm=omp_get_wtime();l.compute();c+=omp_get_wtime()-tm;
    tm=omp_get_wtime();l.finish();f+=omp_get_wtime()-tm;
    if(t%10==0||t==N-1)cerr<<"degree="<<t<<" B="<<rows.size()<<" updates="<<terms+elim
                    <<" prep="<<g<<" run="<<c<<" finish="<<f<<"\n";
  }
  score();
#ifdef GPU
  cerr<<"device seconds="<<deviceSeconds<<"\n";
#endif
  if(archive.directory)cerr<<"peak scratch KiB="<<archive.pages.size()*(archive.bytes/1024)<<"\n";
  rusage u;getrusage(RUSAGE_SELF,&u);
  cerr<<"N="<<N<<" B="<<rows.size()<<" terms="<<terms<<" elim="<<elim<<" outer="<<products<<" stored="<<storage<<" time="<<omp_get_wtime()-start<<" KiB="<<u.ru_maxrss<<"\n";
}
}
int main(int argc,char** argv){
  if(argc!=3||string(argv[2])!="forest"||(N=atoi(argv[1]))<1||N>200||getenv("PARITY")){
    cerr<<"Usage: solver N forest, 1 <= N <= 200\n";return 1;
  }
  forest::solve();
}
#else
// A word distribution is sparse in (first part, index in the suffix
// space). Key 0 denotes epsilon. All pivots have coefficient one.
// No distribution is reduced against a space of another weight budget
// or odd count. Suffix spaces only grow until their layer is reached.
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
using Row=vector<W>;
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
  for(int i=0;i<j.n;i++){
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
  for(int i=0;i<j.n;i++){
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
}
int main(int argc,char**argv){
  epoch=omp_get_wtime();
  string mode=argc==3?argv[2]:"";
  if(argc<2 || argc>3 || (N=atoi(argv[1]))<1 || N>200 ||
     (!mode.empty() && mode!="endpoint")){
    cerr<<"Usage: solver N [endpoint], 1 <= N <= 200\n";return 1;
  }
  const char* filter=getenv("PARITY");
  if(filter && (!mode.empty() || (string(filter)!="0" && string(filter)!="1")))return 2;
  solve(Paths{mode=="endpoint",filter?atoi(filter):-1});
}
#endif

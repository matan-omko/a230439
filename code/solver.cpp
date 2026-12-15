// Symmetric two-composition DP. Each size bound d has its own spaces B[d][o].
// E[d,o][i] is the partner of basis vector i, encoded as first letter + suffix id.
// D=E+transpose(E). Words may end early. Mismatched lengths never score.
#include<bits/stdc++.h>
#include<sys/resource.h>
#include<omp.h>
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
using W=uint32_t;
using Row=vector<W>;
using Ptr=const W*;
constexpr int L=256;
inline int len(W h){return (h&255)+1;}
inline int base(W h){return h&~255u;}
inline int id(W x){return x>>24;}
inline int val(W x){return x&0xffffff;}
inline Ptr nextp(Ptr p){return p+len(*p)+1;}
void pack(Row& r,const V& v,int head=0){
  int last=-1,at=0;
  for(auto [k,c]:v){
    int b=base(k);
    if(b!=last){
      last=b;at=r.size();r.push_back((head<<sh)|b);
    }else ++r[at];
    r.push_back((W(k)<<24)|c);
  }
}
struct Space{
 vector<Row> R;
 vector<int> pivot;
 int size()const{return R.size();}
 void insert(V&& v){
   if(size()>mask)abort();
   pivot.push_back(v.back().k);
   Row r; r.reserve(v.size()+8);pack(r,v);r.shrink_to_fit();
   R.push_back(move(r));
 }
} B[M][3];

// Group storage by last possible use. A slice with head h cannot
// participate after q=h, nor after q=max head of the opposite row.
// A pair looked up in gather has both lifetimes >= q by construction.
struct Slice{Ptr p;int words;};
struct Column{
 Row data;
 vector<Slice> off;
 void clear(){Row().swap(data);vector<Slice>().swap(off);}
};
struct Source{
 Column x[M],y[M];
 int n=0;
 void load(Column *cols,vector<Row>& v,const vector<int>& limit){
   size_t cnt[M]={};bool seen[M]={};
   for(int i=0;i<n;i++)if(limit[i]){
     auto& r=v[i];
     for(size_t k=0;k<r.size();k+=len(r[k])+1){
       int h=r[k]>>sh;
       seen[h]=true;
       cnt[min(h,limit[i])]+=len(r[k])+1;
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
       do{k+=len(r[k])+1;}while(k<r.size()&&int(r[k]>>sh)==h);
       if(!h)continue;
       auto& z=cols[min(h,limit[i])].data;
       cols[h].off[i]={z.data()+z.size(),int(k-a)};
       z.insert(z.end(),r.begin()+a,r.begin()+k);
     }
     Row().swap(r);
   }
 }
 static vector<int> limits(const vector<Row>& v,int n){
   vector<int> ans(n);
   for(int i=0;i<n;i++){
      auto& r=v[i];
      for(size_t k=0;k<r.size();k+=len(r[k])+1)ans[i]=r[k]>>sh;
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
struct Job{
  int a,o,old,n,width,off[M+2];
  Space *dst;
  vector<V> out,rem;
  vector<int> piv,nnz;
  vector<Stripe> stripes;
  vector<Ptr> diag;
  struct Page{vector<Outer> ops;U cost=0;};
  vector<Page> pages;
  U work=0,elim=0;
};
U work=0,elim=0,scan=0;
struct Batch{Job* j; int lo,hi; U cost;};
struct Pending{vector<Outer> ops;U work=0;};
void gather(int d,Job jobs[][M],vector<Job*>& Q){
  int nq=N-d;
  vector<Pending> bucket((nq+1)*3*(d+1));
  #pragma omp parallel for schedule(dynamic,1) if(nq>4)
  for(int q=1;q<=nq;q++){
    for(int o=0;o<3;o++){
      auto& s=src[d+q][o];
      if(!s.n)continue;
      auto emit=[&](int t,Column& z,Column* cols){
        if(t<q%2||z.off.empty())return;
        for(int y=q+1;y<=d+q;y++){
          auto& w=cols[y];if(w.off.empty())continue;
          int k=y-q,b=q%k,a=k-b;
          auto& j=bucket[(q*3+t-q%2)*(d+1)+a];
          for(int i=0;i<s.n;i++){
            if(!z.off[i].words||!w.off[i].words)continue;
            Ptr v=w.off[i].p,ve=v+w.off[i].words;
            int ny=0;for(auto p=v;p<ve;p=nextp(p))ny+=len(*p);
            for(Ptr u=z.off[i].p;u<z.off[i].p+z.off[i].words;u=nextp(u)){
               j.ops.push_back({u,v,ve,b});j.work+=U(len(*u))*ny;
            }
          }
        }
      };
      emit(o,s.x[q],s.y); emit(2-o,s.y[q],s.x);
    }
  }
  for(int a=1;a<=d;a++)for(int o=0;o<3;o++){
    auto &j=jobs[o][a];
    for(int q=1;q<=nq;q++)j.work+=bucket[(q*3+o)*(d+1)+a].work;
    if(j.work){j.a=a;j.o=o;Q.push_back(&j);}
  }
  sort(Q.begin(),Q.end(),[](auto x,auto y){return x->work>y->work;});
  #pragma omp parallel for schedule(dynamic,1) if(Q.size()>5)
  for(int z=0;z<(int)Q.size();z++){
    auto& j=*Q[z];
    int a=j.a,o=j.o,t=2-o-a%2,m=d-a;
    assert(t>=0);
    j.dst=&B[m][t];
    int n=j.n=B[d][o].size();j.out.resize(n);j.rem.resize(n);
    int old=j.old=j.dst->size();int* off=j.off;
    int width=old+1;off[0]=old;
    for(int b=1;b<=m;b++){
      off[b]=width;
      if(b%2<=t)width+=B[m-b][t-b%2].size();
    }
    j.width=off[m+1]=width;
    if(U(max(n,old))+2>=safe)abort();
    j.piv.assign(width,-1); j.nnz.resize(old);j.diag.resize(old);
    // Direct columns are [0,old). Column old denotes epsilon.
    // Split each old pivot row at page boundaries. The last page
    // (diag) is applied when we encounter the pivot in the descending
    // traversal. Defer the earlier pages to the target stripes. No
    // intervening pivot needs those entries before we get there.
    vector<int> first(m+1);
    for(int b=0;b<=m;b++){
      first[b]=j.stripes.size();
      for(int i=off[b];i<off[b+1];i+=L)j.stripes.push_back({i,min(i+L,off[b+1]),{}});
    }
    for(int h=0;h<old;h++){
      int k=j.dst->pivot[h],col=off[k>>sh]+(k&mask);
      assert(j.piv[col]==-1);j.piv[col]=h;
      auto &r=j.dst->R[h];
      for(Ptr p=r.data();p<r.data()+r.size();p=nextp(p)){
        j.nnz[h]+=len(*p);if(base(*p)==base(k)){j.diag[h]=p;break;}
        j.stripes[first[*p>>sh]+((*p&mask)/L)].lower.push_back({p,col,h});
      }
    }
    int np=(n+L-1)/L;
    j.pages.resize(np);
    vector<int> pos(np*(m+1));
    for(int q=1;q<=nq;q++)for(auto g:bucket[(q*3+o)*(d+1)+a].ops)
       ++pos[((*g.u&mask)/L)*(m+1)+g.b];
    for(int i=0;i<np;i++){
       int sum=0;
       for(int b=0;b<=m;b++){auto& v=pos[i*(m+1)+b];int l=v;v=sum;sum+=l;}
       j.pages[i].ops.resize(sum);
    }
    for(int q=1;q<=nq;q++)for(auto g:bucket[(q*3+o)*(d+1)+a].ops){
      int i=(*g.u&mask)/L;
      auto& pg=j.pages[i];pg.ops[pos[i*(m+1)+g.b]++]=g;
      pg.cost+=len(*g.u)*U(g.ve-g.v);
    }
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
U run(const Batch& task){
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
// step. Each (a,o) job owns one distinct destination, B[d-a,2-o-a%2].
void finish(int d,Job& j){
  int m=d-j.a;
  auto& dst=*j.dst;int old=j.old,width=j.width;auto off=j.off;
  vector<U> buf(width);
  vector<V> fresh;
  auto& piv=j.piv;
  for(int i=0;i<j.n;i++){
    auto& v=j.rem[i];if(v.empty())continue;
    auto& out=j.out[i];
    int maxk=v.front().k;
    fill(buf.begin()+old,buf.begin()+maxk+1,0);
    for(auto [k,c]:v)buf[k]=c;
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
      assert(h>=old);
      auto& q=fresh[h-old];j.elim+=q.size();
      U f=P-c;
      for(auto [x,y]:q)buf[x]+=f*y;
      out.push_back({h,c});
    }
    sort(out.begin()+cnt,out.end(),[](Item a,Item b){return a.k<b.k;});
    V().swap(v);
  }
}
double tprep=0,tfinish=0,trun=0;
U sumold=0;
void update(int d){
  double t0=omp_get_wtime();
  Job jobs[3][M];
  vector<Job*> Q; gather(d,jobs,Q);
  vector<Batch> tasks;
  for(auto j:Q){
    for(int i=0;i<j->n;i+=TILE){
      auto &pg=j->pages[i/L];
      if(pg.cost)tasks.push_back({j,i,min(i+TILE,j->n),pg.cost});
    }
  }
  sort(tasks.begin(),tasks.end(),[](auto x,auto y){return x.cost>y.cost;});
  double t1=omp_get_wtime(); tprep+=t1-t0;
  U el=0;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:el) if(tasks.size()>12)
  for(int k=0;k<(int)tasks.size();k++)el+=run(tasks[k]);
  sumold+=el;elim+=el;double t2=omp_get_wtime();trun+=t2-t1;
  #pragma omp parallel for schedule(dynamic,1) if(Q.size()>12)
  for(int k=0;k<(int)Q.size();k++)finish(d,*Q[k]);
  for(auto j:Q){
    work+=j->work;elim+=j->elim;
    for(auto& p:j->pages)scan+=p.ops.size();
  }
  double t3=omp_get_wtime();tfinish+=t3-t2;
  #pragma omp parallel for schedule(dynamic,1) if(Q.size()>12)
  for(int k=0;k<(int)Q.size();k++){
    auto j=Q[k];
    vector<Job::Page>().swap(j->pages);vector<Stripe>().swap(j->stripes);
  }

  for(int o=0;o<=2;o++){
    int n=B[d][o].size();auto& col=E[d][o];col.resize(n);
    #pragma omp parallel for schedule(static) if(n>256)
    for(int i=0;i<n;i++){
      size_t count=0;
      for(int a=1;a<=d;a++)if(!jobs[o][a].out.empty())count+=jobs[o][a].out[i].size();
      auto& v=col[i];v.reserve(count+count/12+2);
      for(int a=1;a<=d;a++)if(!jobs[o][a].out.empty())pack(v,jobs[o][a].out[i],a);
    }
  }
  #pragma omp parallel for schedule(dynamic,1) if(Q.size()>12)
  for(int k=0;k<(int)Q.size();k++)vector<V>().swap(Q[k]->out);
}
void activate(int d){
  #pragma omp parallel for schedule(dynamic,1) if(d>12)
  for(int o=0;o<3;o++){
    auto& s=src[d][o];s.n=E[d][o].size();
    if(s.n){
      auto lim=Source::limits(B[d][o].R,s.n);
      s.load(s.x,B[d][o].R,Source::limits(E[d][o],s.n));
      s.load(s.y,E[d][o],lim);
    }
  }
  #pragma omp parallel for schedule(static) if(N-d>12)
  for(int m=d+1;m<=N;m++)for(auto& s:src[m]){
    s.x[m-d].clear();s.y[m-d].clear();
  }
}
int one(int d,const Row& v){
  int a=0;
  if(v.empty())return 0;
  for(Ptr p=v.data();p<v.data()+v.size();p=nextp(p)){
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
int main(int argc,char**argv){
  epoch=omp_get_wtime();
  cerr<<"CPU count "<<omp_get_num_procs()<<endl;
  if(argc<2||(N=atoi(argv[1]))<1||N>200){
    cerr<<"Usage: solver N [verbose|endpoint], 1 <= N <= 200\n";return 1;
  }
  // endpoint: count gap words from row A to a cut instead (renewal tables).
  const bool endpoint=argc>2&&string(argv[2])=="endpoint", verbose=argc>2&&!endpoint;
  const char* filter=getenv("PARITY");
  int parity=-1;
  if(filter){
    if(string(filter)!="0" && string(filter)!="1")return 2;
    parity=atoi(filter);
  }
  cerr<<"prime "<<P<<" parity "<<parity<<" threads "<<omp_get_max_threads()<<"\n";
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
      if(a==1)for(size_t k=1;k<y.size();k+=2)y[k]=(P+1)/2;
      E[N][a].push_back(move(y));
    }
  }
  for(int d=N;d>=1;--d){
    if(d<N)update(d);
    // Equal heads are dead except for the exact pair ((1),(1)).
    // Every reduction subtracted the same amount from the two sums.
    int ans=0;
    for(int i=0;i<(int)E[d][1].size();++i)ans=add(ans,mul(one(d,B[d][1].R[i]),one(d,E[d][1][i])));
    cout<<N-d+1<<" "<<(endpoint?ans:add(ans,ans))<<"\n";
    activate(d); if(verbose)cerr<<"d="<<d<<" ",report(N);
  }
  cerr<<"prep "<<tprep<<" run "<<trun<<" finish "<<tfinish<<" old "<<sumold<<" new "<<elim-sumold<<"\n";
  report(N);
}

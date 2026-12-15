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
struct Space{
 vector<V> R;
 unordered_map<int,int> pivot;
 int size() const {return (int)R.size();}
 void insert(V&& a){
    if(size()>mask)abort();
    if(!pivot.emplace(a.back().k,size()).second)abort();
    a.shrink_to_fit(); R.push_back(move(a));
 }
} B[M][3];
vector<V> E[M][3]; // first coordinate = smaller (dropped) side tail
struct Outer{
  const Item *u,*ue,*v,*ve;
  int b;
};
// For each output odd count o and each surviving first letter a,
// entries are outer products of two blocks. b is the second part
// generated in this reduction, or 0 when only one part is generated.
struct Job{
  vector<Outer> ops;
  U work=0,elim=0;
  int a,o;
  vector<V> out,rem;
  int old,n,width,off[M+2];
  Space* dst;
  vector<int> piv;
  int tile; bool periodic;
};
U work=0,elim=0,scan=0;
static const Item* start(const V& v,int x){
  return lower_bound(v.data(),v.data()+v.size(),x<<sh,[](Item t,int k){return t.k<k;});
}
void gather(int d, Job jobs[][M]){
  // Source layers have disjoint input memory. Collect a list per q,
  // then lay out the outer products in blocks with common b.
  struct Pending {vector<Outer> ops;U work=0;};
  vector<Pending> bucket((N-d+1)*3*(d+1));
  #pragma omp parallel for schedule(dynamic,1) if(N-d>6)
  for(int q=1;q<=N-d;q++)for(int o=0;o<=2;o++){
    auto &col=E[d+q][o];
    for(int i=0;i<(int)col.size();i++){
      auto &h=col[i];if(h.empty())continue;
      auto &g=B[d+q][o].R[i];
      auto emit=[&](int t,const V& s,const V& z){
        if(t<q%2 || s.empty() || z.empty() || s.back().k>>sh<q || z.back().k>>sh<=q)return;
        auto u=start(s,q),ue=u;
        while(ue<(&s.back()+1)&&ue->k>>sh==q)ue++;
        if(u==ue)return;
        auto v=start(z,q+1);
        while(v<(&z.back()+1)){
          auto ve=v+1;
          int y=v->k>>sh;
          while(ve<(&z.back()+1)&&ve->k>>sh==y)ve++;
          int k=y-q,b=q%k,a=k-b;
          auto &j=bucket[(q*3+t-q%2)*(d+1)+a];
          j.ops.push_back({u,ue,v,ve,b});
          j.work+=U(ue-u)*(ve-v);v=ve;
        }
      };
      emit(o,g,h);emit(2-o,h,g);
    }
  }

  #pragma omp parallel for collapse(2) schedule(dynamic,1) if(d>5)
  for(int a=1;a<=d;a++)for(int o=0;o<3;o++){
    auto& j=jobs[o][a];
    int pos[M]={};
    int m=d-a;
    for(int q=1;q<=N-d;q++){
      auto& u=bucket[(q*3+o)*(d+1)+a];
      j.work+=u.work;
      for(auto& z:u.ops)++pos[z.b];
    }
    int total=0;
    for(int i=0;i<=m;i++){int l=pos[i];pos[i]=total;total+=l;}
    j.ops.resize(total);
    for(int q=1;q<=N-d;q++){
      auto& u=bucket[(q*3+o)*(d+1)+a];
      for(auto& z:u.ops)j.ops[pos[z.b]++]=z;
    }
  }
}
void setup(int d,Job& j){
  int a=j.a,o=j.o,t=2-o-a%2,m=d-a;
  assert(t>=0);
  j.dst=&B[m][t];
  int n=j.n=B[d][o].size();j.out.resize(n);j.rem.resize(n);
  int old=j.old=j.dst->size();int* off=j.off;
  // [0,old) carries the one-part outputs directly in basis coordinates.
  // The rest carries a two-part output's tail, to be reduced. Its first
  // column (old) is epsilon and can arise during elimination.
  int width=old+1;off[0]=old;
  for(int b=1;b<=m;b++){
    off[b]=width;
    if(b%2<=t)width+=B[m-b][t-b%2].size();
  }
  j.width=off[m+1]=width;
  // A given cell receives at most one product per matching block
  // and one for each pivot row. Guard the 64-bit delayed sum.
  U perhead[M]={};
  for(auto& g:j.ops) ++perhead[g.b];
  if(U(old)+2>=safe || U(n)+2>=safe) {
    cerr<<"Choose a smaller prime for this dimension.\n";abort();
  }
  j.periodic=(*max_element(perhead,perhead+M)+old+1>safe);
  j.piv.assign(width,-1);
  for(auto [k,id]:j.dst->pivot)j.piv[off[k>>sh]+(k&mask)]=id;
  j.tile=clamp(200000/max(1,width),16,96)&~3;
}
struct Batch{
 Job* j;
 int lo,hi; U cost;
};
// Work on four rows of the same linear map with one pass over each sparse row.
#include <immintrin.h>
struct alignas(32) Quad {U x[4];};
static inline __m256i load4(const Quad& a){
  return _mm256_load_si256(reinterpret_cast<const __m256i*>(&a));
}
static inline void apply4(Quad& a,__m256i multiplier,int x){
  auto v=_mm256_mul_epu32(multiplier,_mm256_set1_epi64x(x));
  _mm256_store_si256(reinterpret_cast<__m256i*>(&a),_mm256_add_epi64(load4(a),v));
}
U run(int d,const Batch& batch){
  Job& j=*batch.j;
  int width=j.width,old=j.old,lo=batch.lo,hi=batch.hi;
  auto& dst=*j.dst;
  auto off=j.off;
  const auto& piv=j.piv;
  U elim=0;
  vector<Quad> buf(size_t((hi-lo+3)/4)*width);
  // The groups are sorted by b. Unusually long groups get a modular
  // reduction before the next chunk. Reserve old+1 further products
  // for the pivot updates in the same accumulator.
  int last=-1; U terms=0;
  for(auto& g:j.ops){
    if((g.u->k&mask)>=hi||((g.ue-1)->k&mask)<lo)continue;
    if(j.periodic){
      if(g.b!=last){last=g.b;terms=0;}
      if(terms>=safe-old-1){
        int loCol=last?off[last]:0;
        int hiCol=last?off[last+1]:old;
        for(int z=0;z<hi-lo;z+=4){
          Quad* w=buf.data()+size_t(z/4)*width;
          for(int k=loCol;k<hiCol;++k)for(U& c:w[k].x)c%=P;
        }
        terms=0;
      }
      ++terms;
    }
    auto i=g.u;
    if((i->k&mask)<lo){
      if(g.ue-g.u<64)while((i->k&mask)<lo)i++;
      else i=lower_bound(i,g.ue,lo,[](Item v,int k){return (v.k&mask)<k;});
    }
    while(i<g.ue){
      int z=i->k&mask;
      if(z>=hi)break;
      int row=(z-lo)/4;
      Quad* w=buf.data()+size_t(row)*width+(g.b?off[g.b]:0);
      Quad mult{};
      do {
        mult.x[i->k&3]=i->v;
        ++i;
      } while(i<g.ue&&(i->k&mask)<lo+4*row+4);
      auto c=load4(mult);
      for(auto v=g.v;v!=g.ve;++v)apply4(w[v->k&mask],c,v->v);
    }
  }
  for(int i=lo;i<hi;i+=4){
    auto r=buf.data()+size_t((i-lo)/4)*width;
    for(int k=width-1;k>=old;--k){
      __m256i t=load4(r[k]);
      if(_mm256_testz_si256(t,t))continue;
      int h=piv[k];
      Quad f{};
      if(h<0){
        for(int l=0;l<4;l++){
          int c=r[k].x[l]%P;
          if(c)j.rem[i+l].push_back({k,c});
        }
        continue;
      }
      int active=0;
      for(int l=0;l<4;l++){
        int c=r[k].x[l]%P;
        if(c){
          f.x[l]=P-c;
          r[h].x[l]+=c;
          active++;
        }
      }
      if(!active)continue;
      auto &v=dst.R[h];elim+=active*v.size();
      auto mult=load4(f);
      for(auto [x,y]:v)apply4(r[off[x>>sh]+(x&mask)],mult,y);
    }
    for(int h=0;h<old;h++){
      __m256i t=load4(r[h]);
      if(_mm256_testz_si256(t,t))continue;
      for(int l=0;l<4;l++){
        int c=r[h].x[l]%P;
        if(c)j.out[i+l].push_back({h,c});
      }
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

  Job jobs[3][M];gather(d,jobs);
  vector<Job*> Q;
  vector<Batch> tasks;
  for(int o=0;o<3;o++)for(int a=1;a<=d;a++){
     Job& j=jobs[o][a];
     if(!j.ops.size())continue;
     j.a=a;j.o=o;Q.push_back(&j);
     setup(d,j);
     for(int i=0;i<j.n;i+=j.tile){
       int hi=min(j.n,i+j.tile);
       tasks.push_back({&j,i,hi,j.work*(hi-i)/j.n});
     }
  }
  sort(tasks.begin(),tasks.end(),[](auto x,auto y){return x.cost>y.cost;});
  sort(Q.begin(),Q.end(),[](auto x,auto y){return x->work>y->work;});
  double t1=omp_get_wtime(); tprep+=t1-t0;
  U el=0;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:el) if(tasks.size()>12)
  for(int k=0;k<(int)tasks.size();k++)el+=run(d,tasks[k]);
  sumold+=el;elim+=el;double t2=omp_get_wtime();trun+=t2-t1;
  #pragma omp parallel for schedule(dynamic,1) if(Q.size()>12)
  for(int k=0;k<(int)Q.size();k++)finish(d,*Q[k]);
  double t3=omp_get_wtime(); tfinish+=t3-t2;
  for(auto j:Q)work+=j->work,elim+=j->elim,scan+=j->ops.size();
  for(int o=0;o<=2;o++){
    int n=B[d][o].size();auto& col=E[d][o];col.resize(n);
    #pragma omp parallel for schedule(static) if(n>256)
    for(int i=0;i<n;i++){
      size_t count=0;
      for(int a=1;a<=d;a++)if(!jobs[o][a].out.empty())count+=jobs[o][a].out[i].size();
      auto& v=col[i];v.reserve(count);
      for(int a=1;a<=d;a++)if(!jobs[o][a].out.empty())
        for(auto [id,c]:jobs[o][a].out[i])v.push_back({a<<sh|id,c});
    }
  }
}
U peak=0,peakB=0,peakE=0,peakF=0;
// Heads x<=m-d can never occur again: the next reduction from level
// m will consume at least m-d+1. Clear a whole pair if a side vanishes.
void trim(int d){
  U bz=0,ez=0,fz=0;
  #pragma omp parallel for collapse(2) reduction(+:bz,ez,fz) schedule(static,1) if(d>8)
  for(int m=0;m<=N;m++)for(int o=0;o<3;o++){
    auto& b=B[m][o].R;auto& e=E[m][o];
    if(m<d){for(auto& v:b)fz+=v.size();continue;}
    B[m][o].pivot.clear();
    for(size_t i=0;i<b.size();i++){
      if(i>=e.size()){V().swap(b[i]);continue;}
      auto shrink=[&](V& v){
        if(v.empty() || v.front().k>>sh > m-d)return;
        auto u=start(v,m-d+1);
        if(u==v.data()+v.size()){V().swap(v);return;}
        V(u,(const Item*)v.data()+v.size()).swap(v);
      };
      shrink(b[i]);shrink(e[i]);
      if(b[i].empty()||e[i].empty()){V().swap(b[i]);V().swap(e[i]);}
      bz+=b[i].size();ez+=e[i].size();
    }
  }
  peak=max(peak,bz+ez+fz);peakF=max(peakF,fz);peakB=max(peakB,bz);peakE=max(peakE,ez);
}
int one(int d,const V& v){
  int a=0;
  for(auto [k,c]:v){
    if(k>>sh>1)break;
    if(k>>sh==1){
      auto& t=B[d-1][0].R[k&mask];if(!t[0].k)a=add(a,mul(t[0].v,c));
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
  if(argc<2||(N=atoi(argv[1]))<1||N>200){
    cerr<<"Usage: solver N [verbose], 1 <= N <= 200\n";return 1;
  }
  const char* filter=getenv("PARITY");
  int parity=-1;
  if(filter){
    if(string(filter)!="0" && string(filter)!="1")return 2;
    parity=atoi(filter);
  }
  cerr<<"prime "<<P<<" parity "<<parity<<" threads "<<omp_get_max_threads()<<"\n";
  // Count unrestricted words starting A and ending in a cut.
  // E + transpose doubles this count. U = even*, V = even* (1).
  // The two seeds are U x (1)V and V x (1)U.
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
  if(N>1)E[N][0].push_back({{1<<sh,1}});
  E[N][1].push_back({{1<<sh,1}});
  for(int d=N;d>=1;--d){
    if(d<N)update(d);
    // Equal heads are dead except for the exact pair ((1),(1)).
    // Every reduction subtracted the same amount from the two sums.
    int ans=0;
    for(int i=0;i<(int)E[d][1].size();++i)ans=add(ans,mul(one(d,B[d][1].R[i]),one(d,E[d][1][i])));
    cout<<N-d+1<<" "<<ans<<"\n";
    trim(d); if(argc>2)cerr<<"d="<<d<<" ",report(N);
  }
  cerr<<"prep "<<tprep<<" run "<<trun<<" finish "<<tfinish<<" old "<<sumold<<" new "<<elim-sumold<<"\n";
  report(N); cerr<<"peak "<<peak<<" oldB "<<peakB<<" oldE "<<peakE<<" pending "<<peakF<<"\n";
}

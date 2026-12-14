// Rigorous numerical enclosure for the growth constant of index-one pairs.
// See Fold.md for the proof. Build with g++ -O3 -std=c++17 Fold.cpp -o fold
// The bounds use only integers. Keep assertions enabled.
#ifdef NDEBUG
#error Please compile with assertions enabled.
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <limits>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int K=60;  // retain states reachable at total cost at most K
static_assert(3*K < 256);
// A matching uses indices 1..n with one self-mate for the open path.
// Header 0 means ready for the next row change. Otherwise the first
// e positions are reserved for the outgoing matching, the rest are
// the unmatched frontier on the longer of the two sides of the fold.
using State=basic_string<unsigned char>;
// An opposite-row gap e is reserved in advance. Match the input prefix
// to the new output ports in outside-to-inside order. A longer output
// leaves pending ports linked to the reserved positions.
static State begin_run(State s,int e) {
    int d=s.size()-1;
    assert(d<=K && e<=K);
    s[0]=e;
    if(e>d){
        s.resize(2*e-d+1);
        for(int i=d+1;i<=e;++i) s[i]=e+i-d, s[e+i-d]=i;
    }
    return s;
}
// Connect two exposed ends, discarding both. Their former partners are
// linked, or the unique self-mate moves to the remaining partner.
static bool splice(State& s,int i,int j) {
    int a=s[i], b=s[j];
    if(a==j) return false; // a closed component
    if(a==i) s[b]=b;
    else if(b==j) s[a]=a;
    else s[a]=b,s[b]=a;
    return true;
}
// Add one rainbow block to the shorter side. Pair the common part of
// the two sides and renumber the residual suffix of the longer side.
static State advance_even(State s,int q){
    int e=s[0], n=s.size()-1,m=n-e;
    assert(m>0 && m<=K && e<=K && q<=K && n+q<256);
    s.resize(n+q+1);
    for(int i=1;i<=q;++i) s[n+i]=n+q+1-i;
    int h=min(m,q);
    for(int i=1;i<=h;++i) if(!splice(s,e+i,n+i)) return {};
    int start=(q<m?e+h:n+h);
    int z=abs(q-m);
    for(int i=1;i<=z;++i) s[e+i]=s[start+i];
    s.resize(e+z+1);
    for(int i=1;i<=e+z;++i) if(s[i]>e) s[i]-=start-e;
    return s;
}
// No more even blocks this run. Close the remaining fold and turn the
// output ports back to their spatial left-to-right order.
static State finish(State s){
    int e=s[0], n=s.size()-1;
    for(int i=e+1,j=n;i<j;++i,--j) if(!splice(s,i,j)) return {};
    s.resize(e+1);
    reverse(s.begin()+1,s.end());
    for(int i=1;i<=e;++i) s[i]=e+1-s[i];
    s[0]=0;return s;
}
struct Edge{int dest;int weight;};
struct Node{State s; int dist; vector<Edge> out;};
vector<Node> nodes;
struct Hash {
    size_t operator()(State const& s) const {
        return hash<string_view>{}(
            string_view(reinterpret_cast<const char*>(s.data()),s.size()));
    }
};
unordered_map<State,int,Hash> ids;
// Bucketed shortest-distance search. A zero-cost finish can insert a
// new element into the current bucket, so its size is read on each pass.
void build() {
    vector<vector<int>> buckets(K+1);
    auto id=[&](State const& s,int dist){
        auto it=ids.find(s);
        if(it!=ids.end()) {
            int v=it->second;
            if(dist<nodes[v].dist) {
                nodes[v].dist=dist; buckets[dist].push_back(v);
            }
            return v;
        }
        if(dist>K) return -1;
        assert(nodes.size()<numeric_limits<int>::max());
        int v=nodes.size();
        buckets[dist].push_back(v);
        nodes.push_back({s,dist,{}});
        ids.emplace(s,v);
        return v;
    };
    id(State{0,1},0);
    for(int dist=0;dist<=K;++dist) {
        for(size_t r=0;r<buckets[dist].size();++r){
            int u=buckets[dist][r];
            if(nodes[u].dist!=dist)continue;
            State s=nodes[u].s;
            if(s[0]){
                State f=finish(s);
                if(!f.empty() && s[0]>1)id(f,dist);
                if((int)s.size()>s[0]+1)
                    for(int q=2;q<=K-dist;q+=2) {
                        auto v=advance_even(s,q);
                        if(!v.empty())id(v,dist+q);
                    }
            }else{
                for(int e=1;e<=K-dist;e+=2)id(begin_run(s,e),dist+e);
            }
        }

    }
}
// Destinations -1 and -2 stand for an omitted continuation and a completed path.
void edges(){
    for(auto& node:nodes){
        auto s=node.s;
        auto add=[&](State const& t,int weight){
            if(t.empty())return;
            auto it=ids.find(t);
            node.out.push_back({it==ids.end()?-1:it->second,weight});
        };
        if(s[0]) {
            auto f=finish(s);
            if(!f.empty()){
                if(s[0]==1) node.out.push_back({-2,0});
                else add(f,0);
            }
            if((int)s.size()>s[0]+1)
              for(int q=2;q<=K;q+=2) add(advance_even(s,q),q);
        }else
            for(int e=1;e<=K;e+=2) add(begin_run(s,e),e);
    }
}
using U=uint64_t;
using W=__uint128_t;
constexpr U one=U(1)<<60;
constexpr U cap=5*one;
// Bound a single M(num/den). All powers and values have scale one = 2^60.
// Products and their sums use twice as many fractional bits.
pair<U,U> evaluate(U num, U den) {
    assert(den>0 && W(num)*1000<=W(572)*den);
    vector<U> lower(K+2),upper(K+2);
    lower[0]=upper[0]=one;
    for(int i=1;i<=K+1;++i) {
        lower[i]=(W(lower[i-1])*num)/den;
        upper[i]=(W(upper[i-1])*num+den-1)/den;
        assert(lower[i]<=upper[i] && upper[i]<=one);
    }
    const W tail=W(3)*upper[K+1]*cap; // all choices with cost greater than K
    vector<U> a(nodes.size(),0), b(nodes.size(),cap);
    for(int t=0;t<20;++t) {
        for(int i=int(nodes.size())-1;i>=0;--i){
            W lo=0,hi=tail;
            // At most 31 summands of size 5*one^2 and tail <= 15*one^2.
            assert(nodes[i].out.size()<=31);
            for(auto l:nodes[i].out){
                if(l.dest==-2){ lo+=W(one)*one;hi+=W(one)*one; }
                else if(l.dest==-1) hi+=W(upper[l.weight])*cap;
                else {
                    lo+=W(lower[l.weight])*a[l.dest];
                    hi+=W(upper[l.weight])*b[l.dest];
                }
            }
            W left=max<W>(a[i],lo/one);
            W right=min<W>(b[i],(hi+one-1)/one);
            assert(left<=right && right<=cap);
            a[i]=U(left);
            b[i]=U(right);
        }
    }
    cout<<"M("<<num<<"/"<<den<<") in ["<<a[0]<<"/"<<one
        <<","<<b[0]<<"/"<<one<<"]\n";
    return {a[0],b[0]};
}
int main() {
    build();
    cout<<nodes.size()<<" states\n"<<flush;
    edges();
    ids.clear();
    auto low=evaluate(100000000,174864852);
    auto high=evaluate(10000000000ULL,17486485248ULL);
    assert(W(174864852)*10000000000ULL < W(17486485248ULL)*100000000);
    assert(low.first>one && high.second<one);
    cout<<"1.748648520 < lambda < 1.7486485248\n";
}

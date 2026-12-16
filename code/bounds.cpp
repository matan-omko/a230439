// Upper bounds on joint-free gap words (renewal certificate, see README).
// Usage: bounds L N g    -> "t G(t)"           (any start)
//        bounds L N em   -> "t E(t) M(t)"      (cut at the start; M also ends in a cut)
//        bounds L N forest -> prefix counts by number of closed odd parts
// E and M rows count both choices of initial side; the caller halves them.
// A negative step is an opposite-side increment of one, scored only at the
// common endpoint. Exposure above the window L erases the exposed matching.
#include <bits/stdc++.h>
using namespace std;
// Checked 256-bit unsigned integer; aborts on overflow.
struct Z{
 using ull=unsigned long long;
 ull w[4]={};
 Z(ull a=0):w{a}{}
 explicit operator bool() const{return w[0]||w[1]||w[2]||w[3];}
 Z& operator+=(const Z& a){
    __uint128_t x=0;
    for(int i=0;i<4;i++){x+=__uint128_t(a.w[i])+w[i];w[i]=x;x>>=64;}
    if(x)abort();
    return *this;
 }
 friend ostream& operator<<(ostream& os,Z a){
    string s;
    do{
      __uint128_t x=0;
      for(int i=3;i>=0;i--){x=x<<64|a.w[i];a.w[i]=x/10;x%=10;}
      s.push_back('0'+x);
    }while(a);
    return os<<string(s.rbegin(),s.rend());
 }
};
int L,N;bool em,forest;
int maxOdd;
// Each byte is a one-based mate, zero for a permanent end, or an unknown connection.
// During a splice the largest possible one-based mate is 2*L < 127.
constexpr char unknown=127;
struct State{
 string w;
 vector<pair<int,int>> edges;
 bool terminal=false;
};
vector<State> st;
unordered_map<string,int> idx;
int id(string w,int o){
 if(o>maxOdd)return -1;
 // With no spare open ends every exposed path ends at an odd centre.
 if(forest && int(w.size())==o && o<=L)w.assign(o,0);
 // The final byte is the odd count, independent of how many connections were lost.
 w.push_back(o);
 auto [it,ok]=idx.emplace(w,(int)idx.size());
 if(ok)st.push_back({move(w),{}});
 return it->second;
}
string exposed(int d){
 if(d>L)d=L+1+((d-L-1)&1);
 return string(d,0);
}
string rainbow(int d,int offset=0){
 string w=exposed(d);
 if(d<=L)for(int i=0;i<d;i++)if(i!=d-1-i)w[i]=offset+d-i;
 return w;
}
void init(int k){
 string w=st[k].w;
 int o=(unsigned char)w.back();w.pop_back();
 int d=w.size();
 auto join=[&](int x)->int{
    int u=d+x;
    int m=o+(u&1);
    if(m>maxOdd || (forest && m>x))return -1;
    // After forgetting, any new open end might be linked through the hidden interval.
    if(d>L)return id(string(x,unknown),m);
    // Add arcs one at a time, splicing the remaining path ends.
    string p=w+string(x,0);
    for(int i=0;i<u/2;i++){
      int j=u-1-i,l=i>=d?i:p[i]-1,r=j>=d?j:p[j]-1;
      if(l==j || (forest && l<0 && r<0))return -1;
      if(l>=0 && l!=unknown-1)p[l]=r+1;
      if(r>=0 && r!=unknown-1)p[r]=l+1;
      if(i<d)p[i]=0;
      if(j<d)p[j]=0;
    }
    // An odd rainbow also closes its centre, possibly stranding a second permanent end.
    if(forest && u%2 && u/2<d && !p[u/2])return -1;
    string v=p.substr(d);
    for(auto& c:v)if(c!=unknown)c=c>d?c-d:0;
    return id(v,m);
 };
 vector<pair<int,int>> e;
 bool term=!forest && o+(d&1)==2 && join(0)>=0;
 for(int x=1;x<=L;x++){
   int h=id(d+x>L?exposed(d+x):w+rainbow(x,d),o+(x&1));
   if(h>=0)e.push_back({x,h});
   if(forest && x==1)continue;
   h=join(x);
   if(h>=0)e.push_back({x==1?-1:x,h});
 }
 st[k].edges=move(e);st[k].terminal=term;
}
int main(int argc,char**argv){
 assert(argc==4);L=atoi(argv[1]);N=atoi(argv[2]);em=string(argv[3])=="em";
 forest=string(argv[3])=="forest";
 assert(L>=2&&L<63&&N<=200&&(forest||em||string(argv[3])=="g"));
 maxOdd=forest?N:2;
 vector<int> first(N+1);
 // Normalize the first colour. In a forest the last cut fixes the short row.
 for(int t=1;t<=N;t++)first[t]=id(rainbow(t),t&1);
 vector<int> large(maxOdd+1);
 // Exposure and closed odd count always have equal parity, even after forgetting.
 for(int o=0;o<=maxOdd;o++)large[o]=id(exposed(L+1+((L+1+o)&1)),o);
 for(int k=0;k<(int)st.size();k++)init(k);
 idx.clear();
 cerr<<"window "<<L<<" states "<<st.size()<<endl;
 int period=L+1;
 vector<vector<Z>> W(period,vector<Z>(st.size()));
 // Long jumps forget the matching. Sum their sources by time parity and odd count.
 using Counts=vector<array<Z,2>>;
 vector<Counts> totals(N+1,Counts(maxOdd+1));
 Z final,end;
 for(int t=1;t<=N;t++){
   auto& z=W[t%period];
   if(t==1||!em)z[first[t]]+=1;
   for(int o=0;o<=maxOdd && t>L+1;o++)for(int x=0;x<2;x++){
     int a=(t&1)^x;
     if(o+x<=maxOdd)z[large[o+x]]+=totals[t-L-1][o][a];
     // A switch by distance j exposes j vertices and must allow all o permanent ends.
     int from=t-max(L+1,o),next=o+((x^o)&1);
     if(from>0 && next<=maxOdd)z[large[next]]+=totals[from][o][a];
   }
   // In A the implicit closing cut may switch by one without creating a joint.
   Z sum=final,edge=final;
   edge+=end;
   final=0;
   end=0;
   for(size_t k=0;k<st.size();k++)if(z[k]){
     auto& s=st[k];
     if(s.terminal)sum+=z[k];
     totals[t][(unsigned char)s.w.back()][t&1]+=z[k];
     for(auto [x,h]:s.edges){
       if(x<0){
         if(st[h].terminal)final+=z[k];
       }else if(t+x<=N){
         W[(t+x)%period][h]+=z[k];
         if(x==1&&st[h].terminal)end+=z[k];
       }
     }
     z[k]=0;
   }
   cout<<t;
   if(forest){
     for(int o=0;o<=t;o++)cout<<" "<<totals[t][o][t&1];
   }else{
     cout<<" "<<sum;
     if(em)cout<<" "<<edge;
   }
   cout<<"\n";
   for(int o=0;o<=maxOdd;o++)for(int a=0;a<2;a++)totals[t][o][a]+=totals[t-1][o][a];
 }
}

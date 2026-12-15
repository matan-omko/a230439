// Joint-free upper bounds with a cut at the start, and with cuts at both ends.
// A negative step is an opposite-side increment of one. Only score it at
// the common endpoint. The second output counts both choices of initial side.
#include <bits/stdc++.h>
using namespace std;
#include "uint.inc"
int L,N;
struct State{
 string w;
 vector<pair<int,int>> edges;
 bool terminal=false;
};
vector<State> st;
unordered_map<string,int> idx;
int id(string w,int o){
 if(o>2)return -1;
 w.push_back(o);
 auto [it,ok]=idx.emplace(w,(int)idx.size());
 if(ok)st.push_back({move(w)});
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
 int o=w.back();w.pop_back();
 int d=w.size();
 auto join=[&](int x)->int{
    int u=d+x;
    int m=o+(u&1);
    if(m>2)return -1;
    if(d>L||x>L)return id(exposed(x),m);
    // Add arcs one at a time, splicing the remaining path ends.
    string p=w+string(x,0);
    for(int i=0;i<u/2;i++){
      int j=u-1-i,l=i>=d?i:p[i]-1,r=j>=d?j:p[j]-1;
      if(l==j)return -1;
      if(l>=0)p[l]=r+1;
      if(r>=0)p[r]=l+1;
      if(i<d)p[i]=0;if(j<d)p[j]=0;
    }
    string v=p.substr(d);
    for(auto& c:v)c=c>d?c-d:0;
    return id(v,m);
 };
 vector<pair<int,int>> e;
 bool term=o+(d&1)==2 && join(0)>=0;
 for(int x=1;x<=L;x++){
   int h=id(d+x>L?exposed(d+x):w+rainbow(x,d),o+(x&1));
   if(h>=0)e.push_back({x,h});
   h=join(x);
   if(h>=0)e.push_back({x==1?-1:x,h});
 }
 st[k].edges=move(e);st[k].terminal=term;
}
int main(int argc,char**argv){
 L=atoi(argv[1]);N=atoi(argv[2]);assert(L>=1&&L<64&&N<=200);
 vector<int> first(N+1);
 for(int t=1;t<=N;t++)first[t]=id(rainbow(t),t&1);
 int empty[2][3];
 for(int a=L+1;a<=L+2;a++)for(int b=0;b<3;b++)empty[a%2][b]=id(exposed(a),b);
 for(int k=0;k<(int)st.size();k++)init(k);
 cerr<<"window "<<L<<" states "<<st.size()<<endl;
 int period=L+1;
 vector<vector<Z>> W(period,vector<Z>(st.size()));
 // Long jumps to each parity lead to the same state. Prefix sums evaluate them.
 Z totals[201][2][2][3]={};
 Z final,end;
 for(int t=1;t<=N;t++){
   auto& z=W[t%period];if(t==1)z[first[t]]+=1;
   if(t>L+1)for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int o=0;o<3;o++){
     int x=(t&1)^a;
     auto& c=totals[t-L-1][a][b][o];
     if(o+x<=2)z[empty[x^b][o+x]]+=c;
     if(o+(x^b)<=2)z[empty[x][o+(x^b)]]+=c;
   }
   for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int o=0;o<3;o++)
     totals[t][a][b][o]=totals[t-1][a][b][o];
   Z sum=final,edge=final; edge+=end; final=0;end=0;
   for(int k=0;k<st.size();k++)if(z[k]){
     auto& s=st[k];if(s.terminal)sum+=z[k];
     totals[t][t&1][(s.w.size()-1)&1][(int)s.w.back()]+=z[k];
     for(auto [x,h]:s.edges)if(x<0){if(st[h].terminal)final+=z[k];}else if(t+x<=N){W[(t+x)%period][h]+=z[k];if(x==1&&st[h].terminal)end+=z[k];}
     z[k]=0;
   }
   cout<<t<<" "<<sum<<" "<<edge<<"\n";
 }
}

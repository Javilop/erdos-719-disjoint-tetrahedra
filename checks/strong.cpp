// Forest-first check. For every irreducible graph on at most 12 points,
// four times its number of vertices of degree two is less than the edge count.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using msk = unsigned;
int bit(msk q) { return __builtin_ctz(q); }
int pc(msk q){return __builtin_popcount(q);}
msk B(int i){return 1u<<i;}
using graph=array<msk,12>;
graph G;
int h,l,n;
long long trials,shapes,pruned,remaining;
void edge(int i,int j){G[i]^=B(j);G[j]^=B(i);}
bool match(msk M,int k){
 if(k<=0)return true;
 if(pc(M)<2*k)return false;
 int i=bit(M);M^=B(i);
 for(msk a=G[i]&M;a;a&=a-1)if(match(M^B(bit(a)),k-1))return true;
 return match(M,k);
}
bool reject(){
 const msk V=B(n)-1;
 for(msk S=1;S<=V;S++){
   int k=pc(S);if(2*k>n)continue;
   msk I=0;int t=0;
   for(msk R=V^S;R;R&=R-1){
     int i=bit(R);msk a=G[i]&~S;
     if(!a)I|=B(i);
     else if(pc(a)==1&&(G[bit(a)]&~S)==B(i))t++;
   }
   if(match(S|I,k-t/2))return true;
 }
 return false;
}
void finish(int i,int budget){
 if(budget<0)return;
 int d=0;
 for(int j=i;j<h;j++){int r=max(0,3-pc(G[j]));if(r>h-i-1)return;d+=r;}
 if(d>2*budget)return;
 if(i==h){
   trials++;
   if(!reject()){
     cerr<<"survived "<<h<<' '<<l<<" G:";
     for(int j=0;j<n;j++)cerr<<' '<<G[j];
     cerr<<'\n';
     exit(1);
   }
   return;
 }
 int a=max(0,3-pc(G[i]));
 msk W=B(h)-B(i+1);
 for(msk s=W;;s=(s-1)&W){
   int r=pc(s);
   if(a<=r&&r<=budget){
     for(msk k=s;k;k&=k-1)edge(i,bit(k));
     finish(i+1,budget-r);
     for(msk k=s;k;k&=k-1)edge(i,bit(k));
   }
   if(!s)break;
 }
}
int P[9][9];
string root(int i,int prev){
 vector<string> C;
 for(int j=0;j<h;j++)if(j!=prev&&P[i][j])C.push_back(char('a'+P[i][j])+root(j,i));
 sort(C.begin(),C.end());string s="(";
 for(auto& q:C)s+=q;
 return s+")";
}
set<string> seen;
void shapes_rec(int k,int a,int minimum,int r,array<msk,9> C){
 if(k==l){
   vector<string> codes;
   for(int i=0;i<h;i++)if(i==bit(C[i])){
     string best=root(i,-1);
     for(msk j=C[i];j;j&=j-1)best=min(best,root(bit(j),-1));
     codes.push_back(best);
   }
   sort(codes.begin(),codes.end());string sig;
   for(auto& s:codes)sig+=s;
   if(!seen.insert(sig).second)return;
   shapes++;
   // Put vertices of lower current degree first for branching.
   vector<int> p;
   for(int i=0;i<h;i++)p.push_back(i);
   sort(p.begin(),p.end(),[&](int i,int j){return pc(G[i])<pc(G[j]);});
   for(int i=h;i<n;i++)p.push_back(i);
   graph GG=G;G={};
   for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(GG[p[i]]&B(p[j]))edge(i,j);
   finish(0,3*l-r);G=GG;
   return;
 }
 for(int z=minimum;z+k<=l;z++)
  for(int i=0;i<=a&&i<h;i++)for(int j=i+1;j<=a+(i==a)&&j<h;j++)if(C[i]!=C[j]){
    auto D=C;msk group=C[i]|C[j];
    for(msk m=group;m;m&=m-1)D[bit(m)]=group;
    P[i][j]=P[j][i]=z;
    auto put=[&](){int u=h+k;edge(i,u);for(int s=1;s<z;s++)edge(u+s-1,u+s);edge(u+z-1,j);};
    put();shapes_rec(k+z,max(a,j+1),z,r+1,D);put();
    P[i][j]=P[j][i]=0;
  }
}
int main(){
 long long total=0;
 for(h=2;h<=8;h++)for(l=max((h+1)/2,7-h);l<=12-h;l++){
  n=h+l;trials=shapes=0;seen.clear();
  array<msk,9> C{};for(int i=0;i<h;i++)C[i]=B(i);
  shapes_rec(0,0,1,0,C);
  cout<<h<<' '<<l<<' '<<shapes<<' '<<trials<<endl;total+=trials;
 }
 cout<<"checks "<<total<<endl;
}

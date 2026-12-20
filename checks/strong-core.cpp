// Core-first check. Concatenate graph6 from geng -q 2, ..., 8.
// Javi Lopez with OpenAI Codex.
#include <cstdint>
#include <cassert>
#include <string>
#include <iostream>
#include <vector>
#include <algorithm>
#include <utility>
#include <numeric>
using namespace std;
using msk=unsigned;
int pop(msk u){return __builtin_popcount(u);}
int first(msk u){return __builtin_ctz(u);}
msk bit(int i){return 1u<<i;}
msk nb[30];
int l,n,h,eh;
long long trials[17][17],raw[17],pc[17][17],skipped;
bool canadd(msk candidates,msk paid,int k){
 // Seek k further disjoint edges inside the set of paid and isolated vertices.
 if(!k)return true;
 if(pop(candidates)<2*k || pop(candidates&paid)<k)return false;
 msk U=candidates&~paid;
 int i=first(U?U:candidates);
 candidates^=bit(i);
 for(msk z=candidates&nb[i];z;z&=z-1)
   if(canadd(candidates^(z&-z),paid,k-1))return true;
 return canadd(candidates,paid,k);
}
bool valid(msk paid){
 int k=pop(paid);
 msk I=0, rem=(bit(n)-1)^paid;
 while(rem){
  int i=first(rem);rem&=rem-1;
  msk t=nb[i]&~paid;
  if(!t)I|=bit(i);
  else if(pop(t)==1 && (t&rem) && (nb[first(t)]&~paid)==bit(i)){
   --k;rem^=t;
   if(k==0)return true;
  }
 }
 return canadd(I|paid,paid,k);
}
void check(){
 for(int i=0;i<n;++i)assert(pop(nb[i])>=(i<h?3:2) && (i<h||pop(nb[i])==2));
 trials[h][l]++;
 // Test first only neighbourhoods of pairs / independent subsets.
 for(int i=h;i<n;i++)if(valid(nb[i]))return;
 for(int k=2;k*2<=n;k++){
  for(msk m=bit(k)-1; m<bit(n);){
    if(valid(m))return;
    msk low=m&-m,r=m+low;
    m=r|(((m^r)>>2)/low);
  }
 }
 cerr<<"survivor "<<h<<" "<<l<<"\n";
 for(int i=0;i<n;i++)cerr<<nb[i]<<" ";
 cerr<<"\n";exit(3);
}
void flip(int u,int v){nb[u]^=bit(v);nb[v]^=bit(u);}
using pi=pair<int,int>;
vector<pi> nm;
void go(int ofs,int k,int room,vector<int> components){
 if(room<0)return;
 int d=0;
 for(int i=0;i<h;i++)d+=max(3-pop(nb[i]),0);
 int maxextra=min((int)nm.size()-ofs,min(l-k,room));
 if((d+1)/2>maxextra)return;
 if(k==l){check();return;}
 for(int j=ofs;j<(int)nm.size();j++){
  auto [u,v]=nm[j];
  if(components[u]==components[v])continue;
  auto next=components;
  for(int &a:next)if(a==components[v])a=components[u];
  flip(u,h+k);
  for(int len=1;len<=l-k;len++){
   int end=h+k+len-1;
   if(len>=2)flip(end-1,end);
   flip(end,v);
   go(j+1,k+len,room-1,next);
   flip(end,v);
  }
  for(int j=k+1;j<l;j++)flip(h+j-1,h+j);
  flip(u,h+k);
 }
}
int main(){
 string g;
 while(cin>>g){
  h=g[0]-63;assert(2<=h&&h<=8);
  raw[h]++;
  eh=0;
  nm.clear();fill(nb,nb+30,0);
  for(int j=0,c=0;j<h;j++)for(int i=0;i<j;++i,c++){
   if((g[1+c/6]-63)>>(5-c%6)&1){flip(i,j);++eh;}
   nm.emplace_back(i,j);
  }
  for(l=1;h+l<=12;l++){
   n=h+l;
   if(n<7 || h>2*l || eh>=3*l)continue;
   vector<int> comps(h);iota(comps.begin(),comps.end(),0);
   go(0,0,3*l-eh,comps);
  }
 }
 int cnts[]={0,0,2,4,11,34,156,1044,12346};
 long long all=0;
 for(h=2;h<=8;++h){
  assert(raw[h]==cnts[h]);cout<<h<<" "<<raw[h];
  for(l=1;h+l<=12;l++){all+=trials[h][l];cout<<" "<<trials[h][l];}
  cout<<endl;
 }
 cout<<"checks "<<all<<endl;
}

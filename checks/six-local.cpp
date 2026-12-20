// Local list certificates for the six-centre obstruction.

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cassert>
#ifdef NDEBUG
#error Assertions must stay on
#endif
#include <algorithm>
#include <cstdint>
using namespace std;
using msk=unsigned;
msk G[12];int n; msk V;
int pc(msk q){return __builtin_popcount(q);}
int bit(msk q){return __builtin_ctz(q);}
msk B(int i){return 1u<<i;}
msk low(msk x){return x&-x;}
bool matched(msk S,int k){
 if(k<=0)return true;
 while(pc(S)>=2*k){
  int i=bit(S); S^=B(i);
  for(msk z=G[i]&S;z;z^=low(z))if(matched(S^low(z),k-1))return true;
 }
 return false;
}
bool reject(){
 for(msk S=1;S<=V;S++){
   int k=pc(S);if(2*k>n)continue;
   msk I=0;int t=0;
   for(msk R=V^S;R;R^=low(R)){
     int i=bit(R);msk a=G[i]&~S;
     if(!a)I|=B(i);
     else if(pc(a)==1&&(G[bit(a)]&~S)==B(i))t++;
   }
   if(matched(S|I,k-t/2))return true;
 }
 return false;
}
bool cover(msk S,int k){
 for(msk R=S;R;R^=low(R)){
  msk t=G[bit(R)]&S;
  if(!t)continue;
  if(!k)return false;
  return cover(S^low(R),k-1)||cover(S^low(t),k-1);
 }
 return true;
}
bool second(msk S,int k,int r){
 if(r>=k && cover(V,r))return true;
 while(pc(S)>=max(2,2*(k-r))){
  int i=bit(S); S^=B(i);
  for(msk z=G[i]&S;z;z^=low(z)){
   int j=bit(z); G[i]^=B(j);G[j]^=B(i);
   bool hit=second(S^B(j),k,r+1);
   G[i]^=B(j);G[j]^=B(i);
   if(hit)return true;
  }
 }
 return false;
}
bool first(msk S,int k,int r,msk L=0){
 if(r+pc(S)/2<k-1)return false;
 if(!S)return r>0&&cover(V,r+2)&&second(V,k,0);
 int i=bit(S); S^=B(i);
 for(msk z=G[i]&S;z;z^=low(z)){
   int j=bit(z); G[i]^=B(j);G[j]^=B(i);
   bool hit=first(S^B(j),k,r+1,L);
   G[i]^=B(j);G[j]^=B(i);
   if(hit)return true;
 }
 return !(L&G[i])&&first(S,k,r,L|B(i));
}


#include <array>
#include <vector>
#include <string>

using lists=array<msk,5>;
vector<array<msk,64>> perms;
int d,b;
long long normal,triangle,tight,assigns,special;
msk E[15],H[12];
void init(int colors){
 b=colors;perms.clear();
 int pi[6]={0,1,2,3,4,5};
 do{
   array<msk,64> f{};
   for(msk z=1;z<B(b);z++)f[z]=f[z^low(z)]|B(pi[bit(z)]);
   perms.push_back(f);
 }while(next_permutation(pi,pi+b));
 int k=0;
 for(int i=1;i<b;i++)for(int j=0;j<i;j++)E[k++]=B(i)|B(j);
}
bool canonical(lists q){
 for(auto&f:perms){
  lists v{};for(int i=0;i<d;i++)v[i]=f[q[i]];sort(v.begin(),v.begin()+d);
  if(v<q)return false;
 }
 return true;
}
bool assign_twice(const lists& q,msk soft,int i=0,msk a=0,msk w=0){
 if(i==5)return (a&w&soft)!=0;
 for(msk x=q[i]&~a;x;x^=low(x))for(msk y=q[i]&~w&~low(x);y;y^=low(y))
   if(assign_twice(q,soft,i+1,a|low(x),w|low(y)))return true;
 return false;
}
void tight_case(const lists& q){
 assert(d==5&&b==6);
 tight++;
 for(msk R=1;R<B(5);R++){
   msk neighbours=0;
   for(msk t=R;t;t^=low(t))neighbours|=q[bit(t)];
   if(pc(neighbours)<=pc(R))return;
 }
 msk soft=0;
 for(int j=0;j<6;j++){
   int occ=0;for(msk T:q)occ+=!!(T&B(j));
   if(occ<2)return;
   if(occ==2)soft|=B(j);
 }
 assigns++;
 assert(assign_twice(q,soft));
}
void rec(bool tri,lists q={},int pos=0,msk z=3){
 if(pos<d){
  for(msk p=z;p<B(b);p++)if(pc(p)==2||pc(p)==3){
   q[pos]=p;
   rec(tri,q,pos+1,p);
  }
  return;
 }
 if(!tri&&d==5)return tight_case(q);
 if(!tri&&!canonical(q))return;
 int lowY=0;
 for(int i=0;i<d;i++)lowY+=pc(q[i])==2;
 memset(H,0,sizeof H);
 for(int i=0;i<d;i++){
  H[i]=q[i]<<d;
  for(msk T=q[i];T;T^=low(T))H[bit(T)+d]|=B(i);
 }
 int t=b*(b-1)/2;
 n=d+b;V=B(n)-1;
 for(msk W=tri?3:0;W<(tri?8:B(t));W+=tri?4:1){
   if(tri)triangle++;else normal++;
   for(int i=0;i<n;i++)G[i]=H[i];
   for(msk R=W;R;R^=low(R)){
    msk p=E[bit(R)]<<d;
    G[bit(p)]|=p^low(p);
    G[bit(p^low(p))]|=low(p);
   }
   int md=20;
   for(int i=0;i<n;i++)md=min(md,pc(G[i]));
   if(md<(n==5?3:n==6?4:2))continue;
   if(tri){
    if(lowY)assert(reject());
    continue;
   }
   if(d==4){
    if(first(V,d,0)||reject())continue;
   }else if(reject()||first(V,d,0))continue;
   assert(d==3&&b==6&&W+1==B(t)&&!lowY);
   special++;
  }
}
int main(){
 for(d=2;d<=5;d++)for(int z=d+1;z<=6;z++)if(d+z>=5){
  init(z);
  rec(false);
  rec(true);
 }
 printf("regular=%lld exceptional=%lld triangle=%lld tight=%lld assignments=%lld\n",normal,special,triangle,tight,assigns);
 assert(normal==10617568&&special==1&&triangle==1337724&&tight==575757&&assigns==22227);
}

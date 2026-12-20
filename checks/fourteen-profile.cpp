// Lower bounds for pair links by their marks and forced colours. Read graph6.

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

int A[4][4][9][5]={};
int main(){
 char b[500];long long tested=0,picked=0;
 memset(A,0x33,sizeof A);
 while(fgets(b,500,stdin)){
  n=b[0]-63;assert(5<=n&&n<=9);
  V=(1u<<n)-1;
  memset(G,0,sizeof G);
  int k0=10;
  for(int j=1,d=0;j<n;j++)for(int i=0;i<j;i++,d++)
   if(((b[1+d/6]-63)>>(5-d%6))&1){G[i]|=B(j);G[j]|=B(i);}
  tested++;
  for(int i=0;i<n;i++)k0=min(k0,pc(G[i]));
  if(k0<(n==5?3:n==6?4:2))continue;
  if(reject())continue;
  picked++;
  int l=0;
  if(first(V,2,0)){l=1;
    if(first(V,3,0)){l=2;
      if(first(V,4,0))l=3;}}
  for(msk Y=1;Y<=V;Y++){
   int d=pc(Y);if(d+4<n||d>5)continue;
   int h=0,ia=0;msk C=0,T=V^Y;
   for(msk R=Y;R;R^=low(R)){int i=bit(R);h+=pc(G[i]&Y);C|=G[i]&~Y;}
   for(msk R=T;R;R^=low(R))for(msk Z=G[bit(R)]&T;Z;Z^=low(Z)){
     if(low(R)<low(Z))continue;
     ia++;
   }
   msk common=V^Y;
   for(msk R=T;R;R^=low(R))for(msk Z=G[bit(R)]&T;Z;Z^=low(Z))common&=(low(R)|low(Z));
   int k=ia?pc(common):3;
   for(int a=l;a<=3;a++)for(int j=0;j<=k;j++)A[a][j][d][pc(C)]=min(A[a][j][d][pc(C)],h/2);
  }
 }
 fprintf(stderr,"%lld %lld\n",tested,picked);
 for(int a=0;a<4;a++)for(int j=0;j<4;j++){
   printf("%d %d",a+11,j);for(int d=1;d<=5;d++)for(int b=0;b<=4;b++)printf(" %d",min(40,A[a][j][d][b]));puts("");
 }
}

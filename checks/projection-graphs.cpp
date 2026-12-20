// Local projection tests for the four-point deletion lemma. Read graph6.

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

#include <string>
bool shape(int d,int h,int mx,int nz){
 // h <=3. At p=11 only stars with three edges or triangles
 // can occur on d>=4, and d<=5. At d<=3 use the exact list.
 if(!d)return !h;
 if(h==0)return d==1||d==3;
 if(h==1)return d==2||d==3;
 if(h==2)return d==3&&mx==2;
 assert(h==3);
 return d<=5&&(mx==3||nz==3);
}
int main(){
 char b[500];long long tested=0,picked=0,c1=0,c2=0,c3=0;
 int oldn=0;
 while(fgets(b,500,stdin)){
  n=b[0]-63;assert(5<=n&&n<=10);
  if(!oldn)oldn=n;
  assert(oldn==n);
  V=(1u<<n)-1;
  memset(G,0,sizeof G);
  int k0=10;
  for(int j=1,d=0;j<n;j++)for(int i=0;i<j;i++,d++)
   if(((b[1+d/6]-63)>>(5-d%6))&1){G[i]|=B(j);G[j]|=B(i);}
  tested++;
  for(int i=0;i<n;i++)k0=min(k0,pc(G[i]));
  if(k0<(n==5?3:n==6?4:2))continue;
  if(n==10){
    // Is there an induced graph on six vertices with at most four edges?
    int j=0;
    for(msk Y=63;Y<=V;){
     int q=0;
     for(msk R=Y;R;R^=low(R)){q+=pc(G[bit(R)]&Y);if(q>8)break;}
     if(q<=8){j=1;break;}
     unsigned u=low(Y),v=Y+u;
     Y=v+(((v^Y)/u)>>2);
    }
    if(!j)continue;
    ++picked;
    if(first(V,3,0)){++c3;continue;}
    if(!reject()){fprintf(stderr,"survives %s",b);abort();}continue;
  }
  bool one=false,two=false,three=false,four=false;
  for(msk Y=1;Y<=V;Y++){
   int d=pc(Y);if(d+4<n||d>8)continue;
   int h=0,mx=0,nz=0,cross=0;
   for(msk R=Y;R;R^=low(R)){
    int r=pc(G[bit(R)]&Y);h+=r;mx=max(mx,r);nz+=r>0;
    cross+=pc(G[bit(R)]&~Y);
   }
   h/=2;
   if(d>=4&&h<=1)one=true;
   if(d>=4&&h<=2)three=true;
   if(d>=5&&h<=2)four=true;
   if(d>=6&&h<=5)four=true;
   if(h<=3 && !shape(d,h,mx,nz))two=true;
   if(h==0&&cross<4*d)two=true;
  }
  if(!(one||two||three||four))continue;
  picked++;
  if(reject())continue;
  assert(!one);
  if(four){assert(first(V,4,0));c3++;}
  else if(three){assert(first(V,3,0));c2++;}
  else if(two){assert(first(V,2,0));c1++;}
 }
 printf("%d %lld %lld %lld %lld %lld\n",oldn,tested,picked,c1,c2,c3);
}

// Check the ten-vertex weighted graph lemma in the eleven-point proof.
// Input: graph6 on ten vertices, one graph per line (nauty geng 10).
// Masks of ten points use the low ten bits. Masks of edges of K8 use
// the low 28 bits. Two words suffice for the 105 perfect matchings of K8.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <assert.h>
#include <string.h>
#ifdef NDEBUG
#error Run with assertions enabled.
#endif
using u=uint32_t;
using word=uint64_t;
constexpr u S=1023;
int pop(u z){return __builtin_popcount(z);}
int first(u z){assert(z);return __builtin_ctz(z);}
u low(u z){return z&-z;}
u triples[120];
int count_triples;

// Three pairs through the root can be omitted from a 6+5 cover
// if their other ends, together with all their graph neighbours,
// use at most five points after deleting a matching of size <= k.
bool cut(const u G[10],int k){
    for(u Y:triples){
        u seen=0,repeat=0;
        for(u Z=Y;Z;Z&=Z-1){
            u T=G[first(Z)]&~Y;
            repeat|=seen&T;
            seen|=T;
        }
        int need=pop(seen)-2;
        if(need<=0)return true;
        if(need>k)continue;
        // A disappearing neighbour must have just one edge to Y.
        // Each vertex of Y can account for at most one disappearance.
        int have=0;
        for(u Z=Y;Z;Z&=Z-1)have+=!!(G[first(Z)]&seen&~repeat);
        if(have>=need)return true;
    }
    return false;
}
bool independent(const u G[10],u A,int k){
    if(k==0)return true;
    while(pop(A)>=k){
        int i=first(A);
        A^=1u<<i;
        if(independent(G,A&~G[i],k-1))return true;
    }
    return false;
}
// The matching picked so far has been removed from G. A is the unused
// set. Search for a matching of size j>=2 leaving vertex cover <=j.
bool second(u G[10],u A,int j){
    if(j>=2 && independent(G,S,10-j))return true;
    if(j+pop(A)/2<2)return false;
    while(A){
        int i=first(A);A^=1u<<i;
        for(u T=G[i]&A;T;T&=T-1){
            int l=first(T);
            G[i]^=1u<<l;G[l]^=1u<<i;
            bool r=second(G,A^(1u<<l),j+1);
            G[i]^=1u<<l;G[l]^=1u<<i;
            if(r)return true;
        }
    }
    return false;
}
// First choose a maximal matching with h>=3 edges and a vertex cover
// of the remainder of cost <= h+2. Skipped vertices L stay independent.
bool first_phase(u G[10],u A,int h,u L){
    if(!A){
        if(h<3||!independent(G,S,8-h))return false;
        return cut(G,0)||second(G,S,0);
    }
    int i=first(A); A^=1u<<i;
    for(u T=G[i]&A;T;T&=T-1){
        int l=first(T);
        G[i]^=1u<<l;G[l]^=1u<<i;
        bool r=first_phase(G,A^(1u<<l),h+1,L);
        G[i]^=1u<<l;G[l]^=1u<<i;
        if(r)return true;
    }
    return !(G[i]&L)&&first_phase(G,A,h,L|(1u<<i));
}

struct Set {
    word a=0,b=0;
    void remove(Set c){a&=~c.a;b&=~c.b;}
    bool any()const{return a||b;}
    u take(){
        assert(any());
        if(a){u x=__builtin_ctzll(a);a&=a-1;return x;}
        u x=__builtin_ctzll(b);b&=b-1;return x+64;
    }
    void add(u x){
        if(x<64)a|=word(1)<<x;
        else b|=word(1)<<(x-64);
    }
};
u pm[105],m;
Set all,contains[28],disjoint[105];
u edge(int i,int j){assert(i>j);return 1u<<(i*(i-1)/2+j);}
void list_pm(u left,u edges){
    if(!left){assert(m<105);pm[m++]=edges;return;}
    int i=first(left);left^=1u<<i;
    for(u A=left;A;A&=A-1)
        list_pm(left^low(A),edges|edge(first(A),i));
}
u stars[8],inside[256];
void init(){
    for(u Y=0;Y<=S;Y++)if(pop(Y)==3)triples[count_triples++]=Y;
    assert(count_triples==120);
    list_pm(255,0);assert(m==105);
    for(u j=0;j<m;j++){
        for(u E=pm[j];E;E&=E-1)contains[first(E)].add(j);
        for(u k=0;k<m;k++)if(!(pm[j]&pm[k]))disjoint[j].add(k);
        all.add(j);
    }
    for(u V=0;V<=255;V++)
        for(int i=1;i<8;i++)if(V>>i&1)
            for(int j=0;j<i;j++)if(V>>j&1)inside[V]|=edge(i,j);
    for(int i=0;i<8;i++)stars[i]=inside[255]^inside[255^(1u<<i)];
}
// Return true when deleting two edge-disjoint perfect matchings of
// the complete graph cannot destroy all three-edge matchings of H.
bool direct(u H){
    for(u i=0;i<m;i++){
        Set left=disjoint[i];
        u E=H&~pm[i];
        // Quickly discharge some second deletions by an explicit witness.
        for(u j=0;j<m && left.any();j++){
            u A=E&pm[j];
            if(pop(A)==4){left.remove(disjoint[j]);continue;}
            if(pop(A)==3){
                Set avoid=all;
                for(u T=A;T;T&=T-1)avoid.remove(contains[first(T)]);
                left.remove(avoid);
            }
        }
        // Every three-edge matching of K8 extends to a perfect one.
        while(left.any()){
            u R=E&~pm[left.take()];
            bool found=false;
            for(u j=0;j<m;j++)if(pop(R&pm[j])>=3){found=true;break;}
            if(!found)return false;
        }
    }
    return true;
}
bool third(u H){
    // By Tutte--Berge, after the two deletions there would be a set
    // of r points leaving >=r+4 odd components, r=0,1,2.
    u small=0,mid=0,large=0;
    for(int i=0;i<8;i++){
        int d=pop(stars[i]&H);
        if(d<=2)small|=1u<<i;
        if(d<=3)mid|=1u<<i;
        if(d<=4)large|=1u<<i;
    }
    if(pop(small)>=2)return direct(H); // r=0 needs at least two isolates
    if(pop(mid)>=4){ // r=1 needs at least four isolates
        for(int i=0;i<8;i++){
            int c=0;
            for(u A=mid&~(1u<<i);A;A&=A-1)
                if(pop(H&stars[first(A)]&~stars[i])<=2)c++;
            if(c>=4)return direct(H);
        }
    }
    if(pop(large)>=6){ // r=2 needs six isolates
        for(u A=large;A;A=(A-1)&large)if(pop(A)==6){
            u K=inside[A]&H;
            if(pop(K)>6)continue;
            bool small_degree=true;
            for(u T=A;T;T&=T-1)if(pop(K&stars[first(T)])>2){
                small_degree=false;break;
            }
            if(small_degree)return direct(H);
        }
    }
    return true;
}
int weight(u H){
    if(!third(H))return 4;
    Set A=all;
    for(u Z=((1u<<28)-1)^H;Z;Z&=Z-1)A.remove(contains[first(Z)]);
    if(!A.any())return 1;
    Set bad=all;
    while(A.any()&&bad.any())bad.remove(disjoint[A.take()]);
    return bad.any()?0:-2;
}
bool basics(const u G[10],int &threshold){
    threshold=6;
    for(int i=0;i<10;i++){
        if(pop(G[i])<2)return false;
        for(int j=0;j<i;j++){
            if(G[i]>>j&1){
                if(pop((G[i]|G[j])&~((1u<<i)|(1u<<j)))<=1)return false;
            }else{
                if(pop(G[i]|G[j])<=2)return false;
                if(pop(G[i])==2&&pop(G[j])==2)threshold=10;
            }
        }
    }
    return !cut(G,2);
}
bool all_negative(const u G[10],int threshold){
    int cost[10][10]={};
    for(int i=1;i<10;i++)for(int j=0;j<i;j++)if(G[i]>>j&1){
        int M[8],n=0;
        for(int z=0;z<10;z++)if(z!=i&&z!=j)M[n++]=z;
        assert(n==8);
        u Z=0;
        for(int a=1;a<8;a++)for(int b=0;b<a;b++)if(G[M[a]]>>M[b]&1)
            Z|=edge(a,b);
        cost[i][j]=weight(Z);
    }
    int sums[1024]={};
    for(u Y=1;Y<=S;Y++){
        u A=Y&~low(Y);
        int total=sums[A];
        for(u T=A;T;T&=T-1)total+=cost[first(T)][first(Y)];
        sums[Y]=total;
        if(pop(Y)>=threshold&&total>=0)return false;
    }
    return true;
}
int main(){
    init();
    char s[120];
    int counts[46][4]={};
    while(fgets(s,sizeof(s),stdin)){
        assert(strlen(s)==10&&s[0]=='I'&&s[9]=='\n');
        for(int k=1;k<=8;k++)assert(s[k]>=63&&s[k]<=126);
        assert((s[8]-63)%8==0);
        u G[10]={};
        int d=0;
        for(int i=1,n=0;i<10;i++)for(int j=0;j<i;j++,n++)
            if(((s[1+n/6]-63)>>(5-n%6))&1){
                G[i]|=1u<<j;G[j]|=1u<<i;d++;
            }
        counts[d][0]++;
        int threshold;
        if(!basics(G,threshold))continue;
        counts[d][1]++;
        // Cheaper order: two phases first on sparse graphs, weights first on dense ones.
        if(d<=29&&first_phase(G,S,0,0)){counts[d][2]++;continue;}
        if(all_negative(G,threshold)){counts[d][3]++;continue;}
        if(d>29&&first_phase(G,S,0,0)){counts[d][2]++;continue;}
        fprintf(stderr,"Unresolved graph %s",s);
        return 1;
    }
    assert(!ferror(stdin));
    int n=0;
    for(int d=0;d<=45;d++){
        int *a=counts[d];
        assert(a[1]==a[2]+a[3]);
        if(a[0])printf("%d %d %d %d %d\n",d,a[0],a[1],a[2],a[3]);
        n+=a[0];
    }
    assert(n);
    return 0;
}

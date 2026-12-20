// Second evaluation of the weights using literal deletion, with no pruning.
// Give geng -q 8 output to this program. It compares with weight in eleven.cpp.
#define main check_order_ten
#include "eleven.cpp"
#undef main

namespace audit {
u factors[5040], unions[10080];
int nf=0,nu=0,v[8];

u xy(int x,int y) {
    if(x>y)return xy(y,x);
    assert(x<y);
    return 1u<<(y*(y-1)/2+x);
}

// List cyclic orders with 0 first. Successive pairs give every perfect
// matching, and cycles of length eight or two fours give every deletion.
void gen(int k,u unused) {
    if(k<8){
        for(int i=0;i<8;i++)if(unused>>i&1){
            v[k]=i;
            gen(k+1,unused^(1u<<i));
        }
        return;
    }
    u p=0,cycle=0,two=0;
    for(int i=0;i<8;i++){
        if(i%2==0)p|=xy(v[i],v[i+1]);
        cycle|=xy(v[i],v[(i+1)%8]);
        two|=xy(v[i],v[4*(i/4)+(i+1)%4]);
    }
    assert(nf<5040&&nu<10080);
    factors[nf++]=p;
    unions[nu++]=cycle;
    unions[nu++]=two;
}
int compare(const void *p,const void *q){
    const u a=*static_cast<const u*>(p),b=*static_cast<const u*>(q);
    return (a>b)-(a<b);
}
int unique_masks(u *a,int n) {
    qsort(a,n,sizeof(u),compare);
    int i=0;
    for(int j=0;j<n;j++)
        if(!i||a[i-1]!=a[j])a[i++]=a[j];
    return i;
}
bool has(u x,int need){
    for(int i=0;i<nf;i++)
        if(__builtin_popcount(x&factors[i])>=need)return true;
    return false;
}
int literal(u x){
    for(int i=0;i<nu;i++)if(!has(x&~unions[i],3))return 4;
    if(!has(x,4))return 1;
    for(int i=0;i<nf;i++)if(!has(x&~factors[i],4))return 0;
    return -2;
}
u decode(const char *s){
    assert(strlen(s)==7&&s[0]=='G'&&s[6]=='\n');
    u h=0;
    for(int i=1;i<=5;i++){
        assert(63<=s[i]&&s[i]<=126);
        h=h*64+(s[i]-63);
    }
    assert((h&3)==0);
    h>>=2;
    u x=0;
    for(int i=0;i<28;i++){
        x=x*2+(h&1);
        h>>=1;
    }
    return x;
}
int check(){
    v[0]=0;
    gen(1,254);
    nf=unique_masks(factors,nf);
    nu=unique_masks(unions,nu);
    assert(nf==105&&nu==2835);
    int counts[7]={};
    char line[120];
    while(fgets(line,sizeof(line),stdin)){
        u x=decode(line);
        int a=literal(x),b=weight(x);
        if(a!=b){
            fprintf(stderr,"Weights %d and %d differ on %s",a,b,line);
            return 1;
        }
        counts[2+a]++;
    }
    assert(!ferror(stdin));
    assert(counts[0]==4149&&counts[2]==2093&&counts[3]==329&&counts[6]==5775);
    puts("weights verified for 12346 graphs, 105 factors, 2835 deletion unions");
    return 0;
}
} // namespace audit
int main(){
    init();
    return audit::check();
}

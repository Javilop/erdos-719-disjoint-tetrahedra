// Independent pair-profile computation for fzpt5t, paper.tex 1526–1560,1937–1964.
// C++20 with GCC or Clang. Feed all graph6 records on orders 5,..,9 via stdin.
// Pass the local path of checks/fourteen.py as the sole argument, read as data.
// Distinct algorithm for the second matching: choose the complement of a cover.
// The edges inside that complement must themselves be a matching, which then
// has to extend to the proposed size. This uses a subset maximum-matching DP.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Graph=array<int,9>;
int n,V;
vector<int> bysize[10];
int countbits(int u){return __builtin_popcount(u);}
int firstbit(int u){return __builtin_ctz(u);}
void require(bool ok,const char* why){if(!ok)throw runtime_error(why);}
bool independent(const Graph& g,int s){
    while(s){int u=firstbit(s);s&=s-1;if(s&g[u])return false;}
    return true;
}
struct MaxMatching{
    Graph g;
    array<signed char,512> value;
    explicit MaxMatching(const Graph& in): g(in){value.fill(-1);value[0]=0;}
    int get(int s){
        if(value[s]>=0)return value[s];
        int u=firstbit(s),t=s&(s-1),ans=get(t);
        for(int j=g[u]&t;j;j&=j-1)ans=max(ans,1+get(t^(j&-j)));
        return value[s]=ans;
    }
};
bool reducible(const Graph& g){
    MaxMatching mm(g);
    for(int k=1;2*k<=n;k++)for(int s:bysize[k]){
        int outs=V^s,isolates=0,pairs=0;
        for(int t=outs;t;t&=t-1){
            int u=firstbit(t),a=g[u]&outs;
            if(a==0)isolates|=1<<u;
            else if(countbits(a)==1&&(g[firstbit(a)]&outs)==(1<<u)&&a>(1<<u))pairs++;
        }
        if(mm.get(s|isolates)+pairs>=k)return true;
    }
    return false;
}
int pmin;
void check_second(const Graph& h,int r){
    bool cheap=false;
    for(int w:bysize[n-r-2])if(independent(h,w)){cheap=true;break;}
    if(!cheap)return;
    MaxMatching mm(h);
    for(int j=mm.get(V);10+min(j,r+1)>pmin;j--){
        for(int w:bysize[n-j]){
            int endpoints=0;
            bool works=true;
            for(int t=w;t;t&=t-1){
                int u=firstbit(t),adj=h[u]&w;
                if(countbits(adj)>1){works=false;break;}
                if(adj)endpoints|=1<<u;
            }
            if(works&&countbits(endpoints)/2+mm.get(V^endpoints)>=j){
                pmin=10+min(j,r+1);
                return;
            }
        }
    }
}
void pair_off(Graph& h,int s,int r){
    if(10+min(n/2,r+1)<=pmin)return;
    if(s==0){check_second(h,r);return;}
    int u=firstbit(s),t=s&(s-1);
    for(int a=t&h[u];a;a&=a-1){
        int v=firstbit(a);
        h[u]^=1<<v;h[v]^=1<<u;
        pair_off(h,t^(1<<v),r);
        h[u]^=1<<v;h[v]^=1<<u;
        if(pmin==14)break;
    }
}
int table[4][4][5][5];
int graphs=0,passed=0;
array<int,10> census{};
void inspect(const string& code){
    require(code.size()>1,"short record");
    int q=code[0]-63;require(q>=5&&q<=9,"order");
    require(code.size()==size_t(1+(q*(q-1)/2+5)/6),"graph6 length");
    if(n!=q){
        n=q;V=(1<<n)-1;
        for(auto& row:bysize)row.clear();
        for(int s=0;s<=V;s++)bysize[countbits(s)].push_back(s);
    }
    Graph g{};
    for(int i=1,pos=0;i<n;i++)for(int j=0;j<i;j++,pos++){
        unsigned ch=code[1+pos/6];require(ch>=63&&ch<=126,"graph6 character");
        if(((ch-63)>>(5-pos%6))&1)g[i]|=1<<j,g[j]|=1<<i;
    }
    graphs++;census[n]++;
    for(int i=0;i<n;i++)if(countbits(g[i])<(n<=6?n-2:2))return;
    if(reducible(g))return;
    passed++;
    pmin=11;
    for(int r=n/2;r>=1&&pmin<14;r--)
        for(int free:bysize[n-2*r])if(independent(g,free))pair_off(g,V^free,r);
    for(int d=max(1,n-4);d<=5;d++)for(int y:bysize[d]){
        int a=V^y,b=0,j=0;
        for(int t=y;t;t&=t-1){
            int x=firstbit(t);
            b|=g[x]&a;j+=countbits(g[x]&(t&(t-1)));
        }
        // Try every subset of colours required in every internal colour edge.
        int rmax=0;
        if(independent(g,a))rmax=3;
        else for(int w=a;w;w=(w-1)&a){
            if(countbits(w)>2)continue;
            bool good=true;
            for(int k=w;k;k&=k-1)if(!independent(g,a^(k&-k))){good=false;break;}
            if(good)rmax=max(rmax,countbits(w));
        }
        for(int p=pmin;p<=14;p++)for(int r=0;r<=rmax;r++){
            int& cell=table[p-11][r][d-1][countbits(b)];
            cell=min(cell,j);
        }
    }
}
int main(int argc,char** argv) try {
    require(argc==2,"pass path of checks/fourteen.py");
    for(auto& a:table)for(auto& b:a)for(auto& d:b)fill(begin(d),end(d),40);
    string s;
    while(getline(cin,s))inspect(s);
    cout<<"Graph6 "<<graphs<<", survivors "<<passed<<endl;
    require(census==array<int,10>{0,0,0,0,0,34,156,1044,12346,274668},"order census");
    require(graphs==288248&&passed==87774,"graph census");
    ifstream input(argv[1]);
    require(input.good(),"missing generator file");
    string all((istreambuf_iterator<char>(input)),istreambuf_iterator<char>());
    string key="table=\"\"\"";
    auto left=all.find(key);require(left!=string::npos,"table start");left+=key.size();
    auto right=all.find("\"\"\"",left);require(right!=string::npos,"table end");
    istringstream literal(all.substr(left,right-left));
    int entries=0,impossible=0,x;
    for(int p=11;p<=14;p++)for(int r=0;r<=3;r++){
        require((literal>>x)&&x==p,"p index");require((literal>>x)&&x==r,"r index");
        for(int d=1;d<=5;d++)for(int b=0;b<=4;b++){
            require(bool(literal>>x),"short table");
            int found=table[p-11][r][d-1][b];
            if(found!=x)cerr<<p<<' '<<r<<' '<<d<<' '<<b<<" expected "<<x<<" computed "<<found<<endl;
            require(found==x,"profile mismatch");
            entries++;impossible+=found==40;
        }
    }
    string stray;require(!(literal>>stray),"extra literal");
    cout<<"PASS, "<<entries<<" cells, "<<impossible<<" impossible"<<endl;
} catch (const exception& err){cerr<<err.what()<<endl;return 1;}

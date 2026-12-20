// Check positive-hint text LRAT (RUP only) for a plain DIMACS instance.
// Deletions need not remove anything from the set of proved consequences.
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
// Reject bad inputs without an abort or a core dump.
#undef assert
#define assert(cond) do { if (!(cond)) { std::exit(2); } } while (0)
using namespace std;
int main(int argc,char**argv){
 assert(argc==3);
 ifstream cnf(argv[1]),proof(argv[2]);
 string p,fmt;
 int n,m;
 assert(cnf>>p>>fmt>>n>>m);
 assert(p=="p"&&fmt=="cnf"&&n>0&&n<=10000000&&m>0&&m<=10000000);
 vector<vector<int>> clauses(1);
 auto read=[&](istream& in){
   vector<int> v;
   int t;
   while(true){
     assert(in>>t);
     if(!t)break;
     assert(-n<=t&&t<=n);
     v.push_back(t);
   }
   return v;
 };
 for(int i=1;i<=m;i++)clauses.push_back(read(cnf));
 assert((cnf>>ws).eof());
 vector<int> val(n+1);
 long long hints=0;
 int id;
 bool done=false;
 while(proof>>id){
   proof>>ws;
   if(proof.peek()=='d'){
     string skip;
     getline(proof,skip);
     continue;
   }
   assert(id==(int)clauses.size()&&id<1000000000);
   auto v=read(proof);
   bool conflict=false;
   for(int t:v){
     int x=abs(t);
     if(val[x]==(t>0?id:-id))conflict=true;
     val[x]=t>0?-id:id;
   }
   int i;
   while(true){
     assert(proof>>i);
     if(!i)break;
     assert(0<i&&i<id);
     if(conflict)continue;
     int u=0;
     for(int t:clauses[i]){
       int s=val[abs(t)]*(t>0?1:-1);
       assert(s!=id);
       if(s!=-id){
         assert(!u||t==u);
         u=t;
       }
     }
     if(u)val[abs(u)]=u>0?id:-id;
     else conflict=true;
     hints++;
   }
   assert(conflict);
   if(v.empty())done=true;
   clauses.push_back(std::move(v));
 }
 assert(proof.eof()&&done);
 cout<<"RUP verified, original "<<m<<", derived "<<clauses.size()-1-m<<", propagations "<<hints<<'\n';
}

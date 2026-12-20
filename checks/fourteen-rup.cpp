// Positive-hint RUP checker for DIMACS plus uncompressed text LRAT.
// The proof validator deliberately keeps all earlier clauses after deletion.
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
// Reject bad inputs without an abort or a core dump.
#undef assert
#define assert(cond) do { if (!(cond)) { std::exit(2); } } while (0)
using namespace std;

struct Input{
 FILE *f;
 char buf[65536];
 int i=0,n=0;
 explicit Input(const char *s):f(fopen(s,"rb")){assert(f);}
 int get(){
  if(i==n){
   n=(int)fread(buf,1,sizeof buf,f);i=0;
   if(!n){assert(feof(f)&&!ferror(f));return EOF;}
  }
  return (unsigned char)buf[i++];
 }
 int word(){
  int c=get();while(c==' '||c=='\t'||c=='\r'||c=='\n')c=get();
  return c;
 }
 int number(int c){
  bool neg=c=='-';if(neg)c=get();
  assert('0'<=c&&c<='9');
  int x=0;
  do{x=x*10+(c-'0');assert(x<=100000000);c=get();}while('0'<=c&&c<='9');
  assert(c==EOF||c==' '||c=='\t'||c=='\r'||c=='\n');
  return neg?-x:x;
 }
 int number(){return number(word());}
};

int main(int argc,char **argv){
 assert(argc==3);
 Input cnf(argv[1]),proof(argv[2]);
 assert(cnf.word()=='p'&&cnf.word()=='c'&&cnf.get()=='n'&&cnf.get()=='f');
 int n=cnf.number(),m=cnf.number();
 assert(n>0&&n<=1000000&&m>0&&m<=10000000);
 vector<int> lits,mark(n+1);
 vector<size_t> first{0};
 lits.reserve((size_t)6*m);
 auto read=[&](Input& in){
   first.push_back(lits.size());
   for(int a=in.number();a;a=in.number()){
    assert(-n<=a&&a<=n);lits.push_back(a);
   }
 };
 for(int i=1;i<=m;i++)read(cnf);
 assert(cnf.word()==EOF);
 long long hints=0;
 bool done=false;
 for(int c=proof.word();c!=EOF;c=proof.word()){
   int id=proof.number(c);
   c=proof.word();
   if(c=='d'){while(proof.number()){}continue;}
   assert(c!=EOF);
   proof.i--;
   assert(id==(int)first.size()&&id<100000000);
   read(proof);
   bool conflict=false;
   for(size_t j=first[id];j<lits.size();j++){
     int a=lits[j],x=abs(a);
     if(mark[x]==(a>0?id:-id))conflict=true;
     mark[x]=a>0?-id:id;
   }
   for(int k=proof.number();k;k=proof.number()){
     assert(k>=1&&k<id);
     if(conflict)continue;
     int u=0;
     for(size_t j=first[k];j<first[k+1];j++){
       int a=lits[j],s=a>0?mark[a]:-mark[-a];
       assert(s!=id);
       if(s!=-id){assert(!u||u==a);u=a;}
     }
     if(u)mark[abs(u)]=u>0?id:-id;
     else conflict=true;
     hints++;
   }
   assert(conflict);
   if(first[id]==lits.size())done=true;
 }
 assert(done);
 printf("RUP verified, original %d, derived %zu, propagations %lld\n",m,first.size()-1-m,hints);
}

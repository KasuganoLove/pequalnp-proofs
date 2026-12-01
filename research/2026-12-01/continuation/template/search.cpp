#include <bits/stdc++.h>
using namespace std;
struct Rule { int op,a,b; };
struct Graph { int n,m,full,E,eq,lt,gt; vector<uint16_t> ex1,ex2; };
vector<Graph> graphs;
mt19937 rng(96248);
using Program=array<Rule,12>;
int len=10;
int ri(int n) { return rng()%n; }
Rule random_rule(int i) {
  int op;
  if(i)op=ri(11);else {int ops[]={0,1,2,3,4,9,10};op=ops[ri(7)];}
  // 0 E, 1 eq, 2 lt, 3 gt, 4 prev, 5 not, 6 ex, 7 and, 8 or
  if(op<4||op>=9) return {op,0,0};
  if(op==4) return {op,ri(len),0};
  if(op==6) return {op,ri(i),ri(2)};
  return {op,ri(i),ri(i)};
}
void init() {
 for(int n=1;n<=4;n++) for(int m=0;m<(1<<(n*(n-1)/2));m++) {
  Graph g{n,m,(1<<(n*n))-1,0,0,0,0};
  for(int y=0;y<n;y++) for(int x=0;x<n;x++) {
   int b=1<<(y*n+x),lo=min(x,y),hi=max(x,y);
   if(x!=y&&(m&(1<<(hi*(hi-1)/2+lo))))g.E|=b;
   if(x==y)g.eq|=b;if(x<y)g.lt|=b;if(x>y)g.gt|=b;
  }
  g.ex1.resize(1<<(n*n));g.ex2.resize(1<<(n*n));
  for(int w=0;w<=g.full;w++){
   int a=0,b=0;
   for(int y=0;y<n;y++){int mask=((1<<n)-1)<<(y*n);if(w&mask)a|=mask;}
   for(int x=0;x<n;x++){int mask=0;for(int y=0;y<n;y++)mask|=1<<(y*n+x);if(w&mask)b|=mask;}
   g.ex1[w]=a;g.ex2[w]=b;
  }
  graphs.push_back(move(g));
 }
}
uint16_t eval(const Program &p,const Graph &g) {
 array<array<uint16_t,12>,64> hist{};
 array<uint16_t,12> cur{},prev{};
 int T=len*g.n*g.n;
 for(int t=1;t<=T;t++) {
  for(int i=0;i<len;i++) {
   auto r=p[i];
   switch(r.op){
    case 0:cur[i]=g.E;break;case 1:cur[i]=g.eq;break;
    case 2:cur[i]=g.lt;break;case 3:cur[i]=g.gt;break;
    case 4:cur[i]=prev[r.a];break;case 5:cur[i]=g.full^cur[r.a];break;
    case 6:cur[i]=r.b?g.ex2[cur[r.a]]:g.ex1[cur[r.a]];break;
    case 7:cur[i]=cur[r.a]&cur[r.b];break;case 8:cur[i]=cur[r.a]|cur[r.b];break;
    case 9:cur[i]=0;break;case 10:cur[i]=g.full;break;
   }
  }
  if(cur==prev)return cur[len-1];
  for(int d=2;d<=min(t,32);d++) if(cur==hist[(t-d)%64]) {
    int want=t+(T-t)%d;
    return want==t?cur[len-1]:hist[(want-d)%64][len-1];
  }
  hist[t%64]=cur;prev=cur;
 }
 return cur[len-1];
}
double score(const Program&p,bool fast=false) {
 double s=0;
 for(int j: {74,10,2,0}) {
  auto &g=graphs[j];int out=eval(p,g);
  if(j==74)s+=(out!=g.full)*1000;
  else {s+=(out==g.full)*40; s+=4.*__builtin_popcount(out)/(g.n*g.n);}
 }
 if(fast)return s;
 for(int j=0;j<74;j++){
  auto &g=graphs[j];int out=eval(p,g);
  s+=(out==g.full)*2; s+=0.05*__builtin_popcount(out)/(g.n*g.n);
 }
 return s;
}
void print(const Program&p,double sc) {
 cerr<<"score "<<sc<<" length "<<len<<"\n";
 cerr<<"Lean rules: [";
 for(int i=0;i<len;i++){
  if(i)cerr<<", ";auto r=p[i];
  switch(r.op){
   case 0:cerr<<".E 1 2";break;case 1:cerr<<".eq 1 2";break;
   case 2:cerr<<".lt 1 2";break;case 3:cerr<<".lt 2 1";break;
   case 4:cerr<<".prev "<<r.a+1;break;case 5:cerr<<".not "<<r.a+1;break;
   case 6:cerr<<".ex "<<r.b+1<<" "<<r.a+1;break;
   case 7:cerr<<".and "<<r.a+1<<" "<<r.b+1;break;
   case 8:cerr<<".or "<<r.a+1<<" "<<r.b+1;break;
   case 9:cerr<<".E 1 1";break;case 10:cerr<<".eq 1 1";break;
  }
 }
 cerr<<"]\n";
 for(int j=0;j<75;j++){auto&g=graphs[j];int o=eval(p,g);if((o==g.full)!=(j!=74))cerr<<"wrong n="<<g.n<<" m="<<g.m<<" out="<<o<<"\n";}
}
int main(int argc,char**argv) {
 if(argc>1)len=atoi(argv[1]);if(argc>2)rng.seed(atoi(argv[2]));
 if(len<1||len>12){cerr<<"Rule count must be from 1 to 12\n";return 2;}
 init();
 if(argc>3){
  Program p{};ifstream f(argv[3]);
  if(!(f>>len)||len<1||len>12){cerr<<"Invalid encoded rule count\n";return 2;}
  for(int i=0;i<len;i++){
   if(!(f>>p[i].op>>p[i].a>>p[i].b)){cerr<<"Incomplete rule list\n";return 2;}
   auto r=p[i];bool valid=r.op>=0&&r.op<=10;
   if(r.op==4)valid=valid&&r.a>=0&&r.a<len;
   if(r.op>=5&&r.op<=8)valid=valid&&r.a>=0&&r.a<i;
   if(r.op==6)valid=valid&&r.b>=0&&r.b<2;
   if(r.op==7||r.op==8)valid=valid&&r.b>=0&&r.b<i;
   if(!valid){cerr<<"Ill-formed encoded rule "<<i+1<<"\n";return 2;}
  }
  print(p,score(p));return 0;
 }
 double best=-1;Program global{};
 const int POP=60;
 vector<pair<double,Program>> pool;
 Program seed={Rule{0,0,0},Rule{1,0,0},Rule{8,0,1},Rule{5,2,0},Rule{6,3,0},Rule{6,4,1},Rule{6,0,0},Rule{6,6,1},Rule{5,7,0},Rule{8,5,8}};
 if(len==10)pool.push_back({score(seed),seed});
 for(long it=0;;it++){
  Program p;
  if(pool.empty()||ri(100)<8){for(int i=0;i<len;i++)p[i]=random_rule(i);}
  else{
   p=pool[ri(pool.size())].second;int edits=1+(ri(100)<25)+(ri(100)<10)*2;
   for(int k=0;k<edits;k++){int i=ri(len);p[i]=random_rule(i);}
  }
  double sc=score(p);
  if(sc>best+1e-7){best=sc;global=p;cerr<<"iteration "<<it<<"\n";print(p,sc);}
  bool solved=true;for(int j=0;j<75;j++){if((eval(p,graphs[j])==graphs[j].full)!=(j!=74)){solved=false;break;}}
  if(solved){ofstream f("solution.txt");f<<len<<"\n";for(int i=0;i<len;i++)f<<p[i].op<<" "<<p[i].a<<" "<<p[i].b<<"\n";cerr<<"SOLVED\n";return 0;}
  if(pool.size()<POP||sc>=pool.back().first-1e-8){
   if(ri(100)<10&&pool.size()==POP)pool.erase(pool.begin()+ri(POP));
   pool.push_back({sc,p});sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.first>b.first;});if(pool.size()>POP)pool.pop_back();
  }
  if(it%10000==0)cerr<<"progress "<<it<<" best "<<best<<"\n";
  if(it%100000==99999){pool.resize(min((int)pool.size(),5));}
 }
}

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <random>
#include <vector>
using namespace std;
struct G {int a,b,op;};
struct C {vector<G> gs; int out; int err,used,score;};
int n,m,ni,k,ops,bound; uint64_t target,univ; vector<uint64_t> input;
mt19937_64 rng;
int rr(int x){return rng()%x;}
void evaluate(C &c){
 vector<uint64_t> vals=input, deps(ni,0);
 int best=100000,bout=0,berr=0,bused=0;
 for(int j=0;j<k;j++){
  auto g=c.gs[j];uint64_t v=g.op==0?(vals[g.a]&vals[g.b]):g.op==1?(vals[g.a]|vals[g.b]):(vals[g.a]^univ);
  vals.push_back(v);deps.push_back(deps[g.a]|(g.op==2?0:deps[g.b])|(uint64_t(1)<<j));
  int e=__builtin_popcountll(v^target),u=__builtin_popcountll(deps.back());
  int sc=e*100+u;
  if(sc<best){best=sc;bout=ni+j;berr=e;bused=u;}
 }
 c.out=bout;c.err=berr;c.used=bused;c.score=best;
}
C random_c(){C c;for(int j=0;j<k;j++)c.gs.push_back({rr(ni+j),rr(ni+j),rr(ops)});evaluate(c);return c;}
C refill(C src){
 vector<bool> use(ni+k,false);use[src.out]=true;
 for(int j=k-1;j>=0;j--)if(use[ni+j]){use[src.gs[j].a]=true;if(src.gs[j].op!=2)use[src.gs[j].b]=true;}
 vector<int> mp(ni+k);for(int i=0;i<ni;i++)mp[i]=i;
 C c;for(int j=0;j<k;j++)if(use[ni+j]){auto g=src.gs[j];mp[ni+j]=ni+c.gs.size();c.gs.push_back({mp[g.a],g.op==2?mp[g.a]:mp[g.b],g.op});}
 for(int j=c.gs.size();j<k;j++)c.gs.push_back({rr(ni+j),rr(ni+j),rr(ops)});
 evaluate(c);return c;
}
void dump(C c){
 vector<bool> use(ni+k,false);use[c.out]=true;
 for(int j=k-1;j>=0;j--)if(use[ni+j]){use[c.gs[j].a]=true;if(c.gs[j].op!=2)use[c.gs[j].b]=true;}
 vector<int> mp(ni+k);for(int i=0;i<ni;i++)mp[i]=i;
 printf("{\"n\":%d,\"m\":%d,\"target\":%llu,\"error\":%d,\"used\":%d,\"witness\":{\"gates\":[",n,m,(unsigned long long)target,c.err,c.used);
 int t=ni;bool first=true;
 for(int j=0;j<k;j++)if(use[ni+j]){
  mp[ni+j]=t++;auto g=c.gs[j];if(!first)printf(",");first=false;
  printf("[\"%s\",[%d",g.op==0?"and":g.op==1?"or":"not",mp[g.a]);if(g.op!=2)printf(",%d",mp[g.b]);printf("]]");
 }
 printf("],\"output\":%d}}\n",mp[c.out]);fflush(stdout);
}
int main(int argc,char**argv){
 if(argc<8)return 2;n=atoi(argv[1]);m=atoi(argv[2]);target=strtoull(argv[3],nullptr,10);bound=atoi(argv[4]);ops=atoi(argv[5]);int seconds=atoi(argv[6]);rng.seed(strtoull(argv[7],nullptr,10));
 ni=n+m;k=min(60,max(24,bound*3));univ=(uint64_t(1)<<(n*m))-1;
 for(int i=0;i<n;i++){uint64_t v=0;for(int j=0;j<m;j++)v|=uint64_t(1)<<(m*i+j);input.push_back(v);}
 for(int j=0;j<m;j++){uint64_t v=0;for(int i=0;i<n;i++)v|=uint64_t(1)<<(m*i+j);input.push_back(v);}
 auto start=chrono::steady_clock::now();C parent=random_c(),best=parent;uint64_t steps=0,since=0;
 if(argc>8){ifstream in(argv[8]);int count;in>>count;for(int j=0;j<count;j++)in>>parent.gs[j].op>>parent.gs[j].a>>parent.gs[j].b;evaluate(parent);best=parent;}
 while(chrono::duration<double>(chrono::steady_clock::now()-start).count()<seconds){
  C child=parent;int changes=1+(rr(10)==0?rr(5):0);
  for(int q=0;q<changes;q++){int j=rr(k),f=rr(3);if(f==0)child.gs[j].a=rr(ni+j);else if(f==1)child.gs[j].b=rr(ni+j);else child.gs[j].op=rr(ops);}
  evaluate(child);++steps;++since;
  if(child.score<=parent.score)parent=child;
  if(parent.score<best.score){best=parent;since=0;fprintf(stderr,"best error=%d gates=%d steps=%llu\n",best.err,best.used,(unsigned long long)steps);}
  if(best.err==0 && best.used<=bound){dump(best);return 0;}
  if(since>250000){parent=rr(4)?refill(best):random_c();since=0;}
 }
 dump(best);return best.err==0&&best.used<=bound?0:1;
}

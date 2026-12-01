#include <bits/stdc++.h>
using namespace std;
struct Op { uint32_t need; int kind,a,b; };
int nb,nv,target,width,full; vector<int> original,extra; long long tested[3]={0,0,0};
vector<Op> opts[32]; vector<int> vals;
void makeopts(){
 for(auto &v:opts)v.clear();unordered_map<int,int> ids;for(int i=0;i<(int)vals.size();i++)ids[vals[i]]=i;
 for(int a=0;a<(int)vals.size();a++){
  auto it=ids.find(full^vals[a]);if(it!=ids.end())opts[it->second].push_back({1u<<a,2,a,-1});
  for(int b=a+1;b<(int)vals.size();b++)for(int op=0;op<2;op++){
   int v=op?vals[a]|vals[b]:vals[a]&vals[b];it=ids.find(v);
   if(it!=ids.end()&&v!=vals[a]&&v!=vals[b])opts[it->second].push_back({(1u<<a)|(1u<<b),op,a,b});
  }
 }
}
bool test(uint32_t ban,int phase){
 tested[phase]++;uint32_t known=(1u<<nb)-1;Op chosen[32];bool changed=true;
 vector<int> order;
 while(changed){changed=false;for(int t=nb;t<(int)vals.size();t++)if(!((known|ban)>>t&1))for(auto op:opts[t])if((op.need&known)==op.need){known|=1u<<t;chosen[t]=op;order.push_back(t);changed=true;break;}}
 if(!(known>>target&1))return false;
 uint32_t used=0;function<void(int)> rec=[&](int i){if(i<nb||(used>>i&1))return;used|=1u<<i;rec(chosen[i].a);if(chosen[i].b>=0)rec(chosen[i].b);};rec(target);
 if(__builtin_popcount(used)>10)return false;
 cout<<"SUCCESS phase "<<phase+1<<" reachable "<<__builtin_popcount(used)<<"\n";int ren[32];for(int i=0;i<nb;i++)ren[i]=i;int z=nb;
 for(int t:order)if(used>>t&1){ren[t]=z++;auto op=chosen[t];cout<<(op.kind==0?"and":op.kind==1?"or":"not")<<" "<<ren[op.a];if(op.b>=0)cout<<" "<<ren[op.b];cout<<"\n";}
 cout<<"output "<<ren[target]<<" mask "<<vals[target]<<"\n";return true;
}
int main(int argc,char**argv){
 ifstream f(argv[1]);f>>nb>>nv>>target>>width;full=(1<<width)-1;original.resize(nv);for(int&v:original)f>>v;
 set<int> xs;for(int a:original){xs.insert(full^a);for(int b:original){xs.insert(a&b);xs.insert(a|b);}}for(int a:original)xs.erase(a);extra.assign(xs.begin(),xs.end());
 vals=original;makeopts();for(int a=nb;a<nv;a++)if(a!=target&&test(1u<<a,0))return 0;
 for(int e:extra){vals=original;vals.push_back(e);makeopts();for(int a=nb;a<nv;a++)for(int b=a+1;b<nv;b++)if(a!=target&&b!=target&&test((1u<<a)|(1u<<b),1))return 0;}
 for(int ei=0;ei<(int)extra.size();ei++)for(int ej=ei+1;ej<(int)extra.size();ej++){
  vals=original;vals.push_back(extra[ei]);vals.push_back(extra[ej]);makeopts();
  for(int a=nb;a<nv;a++)for(int b=a+1;b<nv;b++)for(int c=b+1;c<nv;c++)if(a!=target&&b!=target&&c!=target&&test((1u<<a)|(1u<<b)|(1u<<c),2))return 0;
 }
 cout<<"NO_REWRITE extra_pool "<<extra.size()<<" delete1 "<<tested[0]<<" delete2_add1 "<<tested[1]<<" delete3_add2 "<<tested[2]<<"\n";
}

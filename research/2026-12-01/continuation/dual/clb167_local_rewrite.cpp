#include <bits/stdc++.h>
using namespace std;
struct Opt { uint32_t mask; int a,b; bool isor; };
int main(){
 vector<int> v={15,240,3840,61440,4369,8738,17476,34952};
 vector<tuple<bool,int,int>> gates={{0,5,2},{1,4,8},{1,0,9},{1,7,6},{1,5,2},{0,1,6},{1,11,1},{0,12,14},{0,0,9},{1,13,10},{1,3,16},{1,12,14},{0,1,7},{1,20,18},{0,17,19},{1,21,15}};
 for(auto [o,a,b]:gates)v.push_back(o?v[a]|v[b]:v[a]&v[b]);
 set<int> xs; for(int a:v)for(int b:v){xs.insert(a&b);xs.insert(a|b);}for(int a:v)xs.erase(a);xs.erase(0);xs.erase(65535);
 vector<int> extra(xs.begin(),xs.end()); long long tested=0;
 for(int ei=0;ei<(int)extra.size();ei++)for(int ej=ei+1;ej<(int)extra.size();ej++){
  vector<int>w=v;w.push_back(extra[ei]);w.push_back(extra[ej]);
  unordered_map<int,int> ids;for(int i=0;i<26;i++)ids[w[i]]=i;
  vector<Opt> ops[26];
  for(int a=0;a<26;a++)for(int b=a+1;b<26;b++)for(int o=0;o<2;o++){
   int val=o?w[a]|w[b]:w[a]&w[b];auto it=ids.find(val);
   if(it!=ids.end() && val!=w[a] && val!=w[b])ops[it->second].push_back({(1u<<a)|(1u<<b),a,b,(bool)o});
  }
  for(int d1=8;d1<20;d1++)for(int d2=d1+1;d2<21;d2++)for(int d3=d2+1;d3<22;d3++){
   uint32_t known=255,ban=(1u<<d1)|(1u<<d2)|(1u<<d3); vector<pair<int,Opt>> steps;
   bool changed=true;while(changed){changed=false;
    for(int t=8;t<26;t++)if(!((known|ban)>>t&1))for(auto op:ops[t])if((op.mask&known)==op.mask){known|=1u<<t;steps.push_back({t,op});changed=true;break;}
   }
   tested++;
   if((known&(3u<<22))==(3u<<22)){
    cout<<"SUCCESS extra "<<extra[ei]<<" "<<extra[ej]<<" dropped "<<d1<<" "<<d2<<" "<<d3<<"\n";
    int ren[26];for(int i=0;i<8;i++)ren[i]=i;int n=8;
    for(auto [t,op]:steps){ren[t]=n++;cout<<(op.isor?"or":"and")<<" "<<ren[op.a]<<" "<<ren[op.b]<<"\n";}
    cout<<"outputs "<<ren[22]<<" "<<ren[23]<<" count "<<steps.size()<<"\n";return 0;
   }
  }
 }
 cout<<"NO_REWRITE tested "<<tested<<" extra_pool "<<extra.size()<<"\n";
}

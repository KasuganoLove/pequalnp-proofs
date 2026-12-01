#define main search_driver_main
#include "search.cpp"
#undef main

vector<Rule> choices(int i) {
 vector<Rule> out;
 for(int o=0;o<4;o++)out.push_back({o,0,0});
 for(int k=0;k<len;k++)out.push_back({4,k,0});
 for(int k=0;k<i;k++) {
  out.push_back({5,k,0});out.push_back({6,k,0});out.push_back({6,k,1});
  for(int l=0;l<=k;l++){out.push_back({7,k,l});out.push_back({8,k,l});}
 }
 return out;
}
bool checkall(const Program&p) {
 for(int j: {74,10,2,0})if((eval(p,graphs[j])==graphs[j].full)!=(j!=74))return false;
 for(int j=0;j<74;j++)if(eval(p,graphs[j])!=graphs[j].full)return false;
 print(p,score(p));ofstream f("insert-solution.txt");f<<len<<"\n";for(int i=0;i<len;i++)f<<p[i].op<<" "<<p[i].a<<" "<<p[i].b<<"\n";return true;
}
int main() {
 init();len=10;
 Program base={Rule{0,0,0},Rule{4,6,0},Rule{3,0,0},Rule{7,1,0},Rule{5,3,0},Rule{7,4,2},Rule{6,5,1},Rule{6,6,0},Rule{8,4,7}};
 long count=0;
 for(int pos=0;pos<=9;pos++) {
  Program p{};for(int i=0;i<9;i++) {Rule r=base[i];if(r.op>=4)r.a+=r.a>=pos;if(r.op>=7)r.b+=r.b>=pos;p[i+(i>=pos)]=r;}
  for(auto added:choices(pos)) {
   p[pos]=added;
   if(checkall(p))return 0;
   for(int rule=0;rule<len;rule++)if(rule!=pos){
    auto old=p[rule];
    if(old.op==4||(old.op>=5&&pos<rule)){
     p[rule].a=pos;
     if(checkall(p))return 0;
     for(int rule2=0;rule2<len;rule2++)if(rule2!=pos&&rule2!=rule){
      auto old2=p[rule2];
      if(old2.op==4||(old2.op>=5&&pos<rule2)) {p[rule2].a=pos;if(checkall(p))return 0;p[rule2]=old2;}
      if(old2.op>=7&&pos<rule2) {p[rule2].b=pos;if(checkall(p))return 0;p[rule2]=old2;}
     }
     p[rule]=old;
    }
    if(old.op>=7&&pos<rule){p[rule].b=pos;if(checkall(p))return 0;p[rule]=old;}
   }
   for(int oldwire=0;oldwire<len;oldwire++)if(oldwire!=pos) {
    Program q=p;
    for(int j=0;j<len;j++)if(j!=pos) {
     if(q[j].op==4||(q[j].op>=5&&pos<j)){if(q[j].a==oldwire)q[j].a=pos;}
     if(q[j].op>=7&&pos<j&&q[j].b==oldwire)q[j].b=pos;
    }
    if(checkall(q))return 0;
   }
   count++;
  }
  cerr<<"finished insertion position "<<pos<<" rule choices "<<count<<"\n";
 }
 cerr<<"No candidate in insertion family\n";
}

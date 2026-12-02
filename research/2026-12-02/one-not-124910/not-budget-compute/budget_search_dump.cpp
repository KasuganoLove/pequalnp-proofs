// Research runner for BudgetCompute.lean.  No C++ result is a Lean certificate.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <unordered_map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using U = uint64_t;
struct Bits {
  std::array<U,5> v{};
  bool operator==(const Bits& b) const { return v==b.v; }
  Bits operator|(const Bits& b) const { Bits x; for(int i=0;i<5;i++)x.v[i]=v[i]|b.v[i]; return x; }
  Bits operator&(const Bits& b) const { Bits x; for(int i=0;i<5;i++)x.v[i]=v[i]&b.v[i]; return x; }
  Bits operator^(const Bits& b) const { Bits x; for(int i=0;i<5;i++)x.v[i]=v[i]^b.v[i]; return x; }
  void set(int i){v[i/64]|=U(1)<<(i%64);}
};

struct Flat {
  std::array<U,3> v{};
  bool operator==(const Flat& b)const{return v==b.v;}
  Flat operator|(const Flat& b)const{Flat x;for(int i=0;i<3;i++)x.v[i]=v[i]|b.v[i];return x;}
  Flat operator&(const Flat& b)const{Flat x;for(int i=0;i<3;i++)x.v[i]=v[i]&b.v[i];return x;}
  Flat operator^(const Flat& b)const{Flat x;for(int i=0;i<3;i++)x.v[i]=v[i]^b.v[i];return x;}
  Flat operator~()const{Flat x;for(int i=0;i<3;i++)x.v[i]=~v[i];return x;}
  bool any()const{return v[0]||v[1]||v[2];}
  void set(int i){v[i/64]|=U(1)<<(i%64);}
  bool test(int i)const{return (v[i/64]>>(i%64))&1;}
};
struct Spare {
  std::array<Flat,4> p{};
  bool valid=true; Flat bad;
  Spare minus(Flat m)const{
    Spare q=*this;
    for(int i=0;i<4;i++){q.p[i]=p[i]^m;m=m&~p[i];}
    q.bad=bad|m;q.valid=!q.bad.any();return q;
  }
};
struct W { U tt=0;Flat a,b,c;Bits lo,hi,s0,s1; };

struct State { int n=0; U ls=0; Spare pz; std::array<W,16> ws{}; };
struct Gate { char op; U a,b,z; };
static U sub(U a,U b){return a>=b?a-b:0;}
struct TimedOut {};


struct LaneHash {
  size_t operator()(const std::array<U,3>&x)const{
    U h=0x9e3779b97f4a7c15ULL;
    for(U a:x)h^=a+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);
    return h;
  }
};
struct Search {
  U cell,target,ngoal,guard=0,binit=0;
  int K,budget; bool strongZero;
  double timeout; size_t maxMemo;
  std::vector<std::pair<U,int>> lanes;
  std::vector<std::pair<int,int>> pairs;
  std::vector<W> inputs;
  Bits full;
  std::chrono::steady_clock::time_point start,lastProgress;
  
  U calls=0,candidates=0,memoHits=0;
  std::array<U,31> callsByBudget{};
  U rejectedPor=0,rejectedLane=0,rejectedFresh=0,rejectedDirection=0;
  std::unordered_map<std::array<U,3>,U,LaneHash> conflicts;
  
  bool collectEnabled=false;
  std::ofstream* childOutput=nullptr;
  size_t childIndex=0;
  template<size_t N> void writeWords(const std::array<U,N>&v){
    *childOutput<<"[";
    for(size_t i=0;i<N;i++){if(i)*childOutput<<",";*childOutput<<v[i];}
    *childOutput<<"]";
  }
  void writeChild(const State&s,int k,int b,U usedCalls,U usedCandidates,double seconds,bool found){
    auto&o=*childOutput;
    o<<"{\"child_index\":"<<childIndex++<<",\"k\":"<<k<<",\"budget\":"<<b
      <<",\"ls\":"<<s.ls<<",\"calls\":"<<usedCalls<<",\"candidates\":"<<usedCandidates
      <<",\"seconds\":"<<seconds<<",\"found\":"<<(found?"true":"false")<<",\"gate\":[";
    const auto&g=path.back();o<<"\""<<g.op<<"\","<<g.a<<","<<g.b<<","<<g.z<<"],\"spare_planes\":[";
    for(int i=0;i<4;i++){if(i)o<<",";writeWords(s.pz.p[i].v);}o<<"],\"wires\":[";
    for(int i=0;i<s.n;i++){
      if(i)o<<",";const auto&w=s.ws[i];o<<"{\"tt\":"<<w.tt;
      o<<",\"lo_words\":";writeWords(w.lo.v);
      o<<",\"hi_words\":";writeWords(w.hi.v);
      o<<",\"s0_words\":";writeWords(w.s0.v);
      o<<",\"s1_words\":";writeWords(w.s1.v);
      o<<",\"a_bits\":";writeWords(w.a.v);
      o<<",\"b_bits\":";writeWords(w.b.v);
      o<<",\"c_bits\":";writeWords(w.c.v);o<<"}";
    }
    o<<"]}\n";o.flush();
  }


  std::array<U,31> callsByK{};
  std::unordered_set<std::string> memo;
  std::vector<Gate> path,solution;
  size_t rootIndex=0,rootTotal=0;

  double elapsed() const {return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();}
  void checkTime(){
    auto now=std::chrono::steady_clock::now();
    if(std::chrono::duration<double>(now-lastProgress).count()>10){
      std::cerr<<"progress seconds="<<elapsed()<<" root="<<rootIndex<<"/"<<rootTotal
        <<" calls="<<calls<<" candidates="<<candidates<<" memo="<<memo.size()<<"\n";
      lastProgress=now;
    }
    if(elapsed()>timeout)throw TimedOut{};
  }
  
  bool laneOK(const Spare& pz){
    if(!pz.valid){++rejectedLane;if(collectEnabled)++conflicts[pz.bad.v];}
    return pz.valid;
  }

  Bits cut(bool d,const State&s)const{
    Bits z; for(int i=0;i<s.n;i++)z=z|(d?s.ws[i].s1:s.ws[i].s0); return z;
  }
  bool disjRec(const State&s,int i,Bits r0,Bits sa,const std::array<Bits,17>&suf)const{
    if((r0|sa)==full)return true;
    if(i==s.n)return false;
    const W&w=s.ws[i]; Bits r1=r0|w.s0,s1=sa|(w.hi&w.s1);
    if(r1==r0)return ((r0|s1|suf[i+1])==full)&&disjRec(s,i+1,r0,s1,suf);
    if(s1==sa)return ((r1|sa|suf[i+1])==full)&&disjRec(s,i+1,r1,sa,suf);
    return (((r1|sa|suf[i+1])==full)&&disjRec(s,i+1,r1,sa,suf)) ||
      (((r0|s1|suf[i+1])==full)&&disjRec(s,i+1,r0,s1,suf));
  }
  bool disjPair(const State&s)const{
    if(cut(false,s)==full)return true;
    std::array<Bits,17>suf{};
    for(int i=s.n-1;i>=0;i--)suf[i]=suf[i+1]|s.ws[i].s1;
    return disjRec(s,0,Bits{},Bits{},suf);
  }
  bool goal(const State&s)const{return s.n==1&&s.ws[0].tt==target;}
  bool fresh(U z,const State&s)const{
    if(z==0||z==cell)return false;
    for(int i=0;i<s.n;i++)if(s.ws[i].tt==z)return false;
    return true;
  }
  bool por(U ls,U a,U b,U z)const{return !ls||ls==a||ls==b||z>ls;}
  bool por1(U ls,U a,U z)const{return !ls||ls==a||z>ls;}
  bool finish(const std::vector<Gate>&tail={}){
    solution=path; solution.insert(solution.end(),tail.begin(),tail.end()); return true;
  }
  bool base(int k,int b,const State&s){
    if(goal(s))return finish();
    if(k==0||s.n==0||s.n>k+1)return false;
    if(s.n==1){U a=s.ws[0].tt; return b>0&&a==ngoal&&finish({{'N',a,0,target}});}
    U a=s.ws[0].tt,bb=s.ws[1].tt,ab=a&bb,aob=a|bb;
    if(k==2&&(a==target||bb==target))return finish();
    if(s.n==2){
      if(ab==target)return finish({{'A',a,bb,target}});
      if(aob==target)return finish({{'O',a,bb,target}});
      if(k==1||b==0)return false;
      if(ab==ngoal)return finish({{'A',a,bb,ab},{'N',ab,0,target}});
      if(aob==ngoal)return finish({{'O',a,bb,aob},{'N',aob,0,target}});
      U na=cell^a,nb=cell^bb;
      if((na&bb)==target)return finish({{'N',a,0,na},{'A',na,bb,target}});
      if((na|bb)==target)return finish({{'N',a,0,na},{'O',na,bb,target}});
      if((a&nb)==target)return finish({{'N',bb,0,nb},{'A',a,nb,target}});
      if((a|nb)==target)return finish({{'N',bb,0,nb},{'O',a,nb,target}});
      return false;
    }
    U c=s.ws[2].tt;
    if(c==target)return finish();
    auto test=[&](char op1,U x,U y,char op2,U z){
      U t=op1=='A'?(x&y):(x|y); U v=op2=='A'?(t&z):(t|z);
      return v==target&&finish({{op1,x,y,t},{op2,t,z,v}});
    };
    return test('A',a,bb,'A',c)||test('O',a,bb,'O',c)||
      test('A',a,bb,'O',c)||test('O',a,bb,'A',c)||
      test('A',a,c,'O',bb)||test('O',a,c,'A',bb)||
      test('A',bb,c,'O',a)||test('O',bb,c,'A',a);
  }
  std::string key(int k,int b,const State&s)const{
    std::vector<std::array<U,7>> wires;
    for(int i=0;i<s.n;i++)wires.push_back({s.ws[i].tt,s.ws[i].a.v[0],s.ws[i].a.v[1],s.ws[i].a.v[2],s.ws[i].b.v[0],s.ws[i].b.v[1],s.ws[i].b.v[2]});
    std::sort(wires.begin(),wires.end());
    std::string z;
    auto add=[&](U x){for(int i=0;i<8;i++)z.push_back(char(x>>(8*i)));};
    add(k);add(b);add(s.ls);for(const auto&p:s.pz.p)for(U x:p.v)add(x);
    for(const auto&w:wires)for(U x:w)add(x);
    return z;
  }
  State child(const State&s,const W&z,int i,int j,bool keepI,bool keepJ,const Spare& pz)const{
    State r;r.ls=z.tt;r.pz=pz;r.ws[r.n++]=z;
    if(keepI)r.ws[r.n++]=s.ws[i];
    if(keepJ)r.ws[r.n++]=s.ws[j];
    for(int q=0;q<s.n;q++)if(q!=i&&q!=j)r.ws[r.n++]=s.ws[q];
    return r;
  }
  bool call(int nk,int b,const State&s,bool chkT,bool chkS){
    if(chkT&&!(cut(false,s)==full))return false;
    if(!chkT&&chkS&&!disjPair(s))return false;
    
    if(childOutput&&nk==K-1){
      U oldCalls=calls,oldCandidates=candidates;double oldTime=elapsed();
      bool found=run(nk,b,s);
      writeChild(s,nk,b,calls-oldCalls,candidates-oldCandidates,elapsed()-oldTime,found);
      return found;
    }
    return run(nk,b,s);

  }
  bool binary(int nk,int b,const State&s,bool d,int i,int j,bool isOr){
    ++candidates;
    const W&a=s.ws[i],&bb=s.ws[j];
    W z;z.tt=isOr?(a.tt|bb.tt):(a.tt&bb.tt);
    if(!por(s.ls,a.tt,bb.tt,z.tt)){++rejectedPor;return false;}
    z.a=isOr?(a.a&bb.a):(a.a|bb.a);
    z.b=isOr?(a.b|bb.b):(a.b&bb.b);z.c=z.a|z.b;
    Spare pz0=s.pz.minus(z.c&~(a.c&bb.c));
    
    if(!laneOK(pz0))return false;
    if(!fresh(z.tt,s)){++rejectedFresh;return false;}

    z.lo=isOr?(a.lo|bb.lo):(a.lo&bb.lo);
    z.hi=isOr?(a.hi|bb.hi):(a.hi&bb.hi);z.s1=z.lo^z.hi;z.s0=z.lo&z.s1;
    Bits base=d?z.s1:z.s0;
    for(int q=0;q<s.n;q++)if(q!=i&&q!=j)base=base|(d?s.ws[q].s1:s.ws[q].s0);
    int sz=s.n,mx=nk+1;
    path.push_back({isOr?'O':'A',a.tt,bb.tt,z.tt});
    bool found=false;
    if(sz-1<=mx&&base==full)
      found=call(nk,b,child(s,z,i,j,false,false,pz0),false,d&&sz==mx);
    Spare pza=pz0.minus(a.c),pzb=pz0.minus(bb.c),pzab=pza.minus(bb.c);
    if(!found&&sz<=mx&&laneOK(pza)&&(base|(d?a.s1:a.s0))==full)
      found=call(nk,b,child(s,z,i,j,true,false,pza),d&&sz==mx,d&&sz+1==mx);
    if(!found&&sz<=mx&&laneOK(pzb)&&(base|(d?bb.s1:bb.s0))==full)
      found=call(nk,b,child(s,z,i,j,false,true,pzb),d&&sz==mx,d&&sz+1==mx);
    if(!found&&sz+1<=mx&&laneOK(pzab))
      found=call(nk,b,child(s,z,i,j,true,true,pzab),d&&sz+1==mx,d&&sz+2==mx);
    path.pop_back();return found;
  }
  bool unary(int nk,int b,const State&s,bool d,int i){
    ++candidates;
    const W&a=s.ws[i];W z;z.tt=cell^a.tt;
    if(!por1(s.ls,a.tt,z.tt)){++rejectedPor;return false;}
    Spare pz0=s.pz.minus(a.c);
    
    if(!laneOK(pz0))return false;
    if(!fresh(z.tt,s)){++rejectedFresh;return false;}

    z.lo=full^a.lo;z.hi=full^a.hi;z.s0=a.hi&a.s1;z.s1=a.s1;
    z.a=a.b;z.b=a.a;z.c=a.c;
    Bits base=d?z.s1:z.s0;
    for(int q=0;q<s.n;q++)if(q!=i)base=base|(d?s.ws[q].s1:s.ws[q].s0);
    int sz=s.n,mx=nk+1;
    path.push_back({'N',a.tt,0,z.tt});bool found=false;
    if(sz<=mx&&base==full)
      found=call(nk,b-1,child(s,z,i,-1,false,false,pz0),d&&sz==mx,d&&sz+1==mx);
    Spare pza=pz0.minus(a.c);
    if(!found&&sz+1<=mx&&laneOK(pza))
      found=call(nk,b-1,child(s,z,i,-1,true,false,pza),d&&sz+1==mx,d&&sz+2==mx);
    path.pop_back();return found;
  }
  bool run(int k,int b,const State&s){
    ++calls;++callsByK[k];++callsByBudget[b];if((calls&16383)==0)checkTime();
    if(k<=2)return base(k,b,s);
    if(goal(s))return finish();
    bool tight=s.n==k+1;
    bool d=!(tight||(strongZero&&b==0));
    if(!d&&!(cut(false,s)==full)){++rejectedDirection;return false;}
    std::string memoKey;
    if(maxMemo){memoKey=key(k,b,s);if(memo.count(memoKey)){++memoHits;return false;}}
    for(int i=0;i<s.n;i++)for(int j=i+1;j<s.n;j++){
      if(binary(k-1,b,s,d,i,j,false)||binary(k-1,b,s,d,i,j,true))return true;
    }
    if(!tight&&b>0)for(int i=0;i<s.n;i++)if(unary(k-1,b,s,d,i))return true;
    if(maxMemo&&memo.size()<maxMemo)memo.insert(std::move(memoKey));
    return false;
  }
  W mkW(U tt)const{
    W w;w.tt=tt;
    for(size_t i=0;i<pairs.size();i++){
      if((tt>>pairs[i].first)&1)w.lo.set(i);
      if((tt>>pairs[i].second)&1)w.hi.set(i);
    }
    w.s1=w.lo^w.hi;w.s0=w.lo&w.s1;
    for(size_t i=0;i<lanes.size();i++){
      U m=lanes[i].first;
      if((tt&m)==0)w.a.set(i);
      if((tt&m)==m)w.b.set(i);
    }
    w.c=w.a|w.b;return w;
  }
  std::vector<State> roots(){
    std::vector<State> all;
    for(unsigned mask=1;mask<(1u<<inputs.size());mask++){
      State s;
      for(size_t i=0;i<inputs.size();i++)if((mask>>i)&1){s.ws[s.n++]=inputs[i];}
      
      for(size_t j=0;j<lanes.size();j++){
        int spare=K-lanes[j].second;
        for(int i=0;i<s.n;i++)spare-=s.ws[i].c.test(j);
        if(spare<0){s.pz.valid=false;s.pz.bad.set(j);continue;}
        for(int bit=0;bit<4;bit++)if((spare>>bit)&1)s.pz.p[bit].set(j);
      }

      if(s.n>K+1||!laneOK(s.pz)||!(cut(s.n!=K+1,s)==full))continue;
      if(s.n==K&&!disjPair(s))continue;
      all.push_back(s);
    }
    return all;
  }
  void init(){
    target=13341038215ULL&cell;ngoal=cell^target;
    for(int p=0;p<36;p++)if((target>>p)&1)
      for(int q=0;q<36;q++)if(((ngoal>>q)&1)){pairs.push_back({p,q});full.set(pairs.size()-1);}
    for(size_t i=0;i<lanes.size();i++){
      if(lanes[i].second>K+1||K-lanes[i].second>=16)throw std::runtime_error("lane range");
    }
    std::vector<U> in={63,4032,258048,16515072,1056964608,67645734912ULL,
      1090785345,2181570690,4363141380,8726282760,17452565520ULL,34905131040ULL};
    std::unordered_set<U> seen;
    for(U x:in){x&=cell;if(x&&x!=cell&&seen.insert(x).second)inputs.push_back(mkW(x));}
  }
  void execute(){
    init();auto rs=roots();rootTotal=rs.size();
    
    start=lastProgress=std::chrono::steady_clock::now();
    collectEnabled=true;
    unsigned targetInput=std::getenv("BUDGET_INPUT_MASK")?std::stoul(std::getenv("BUDGET_INPUT_MASK")):0;

    
    std::ofstream childFile;
    if(const char*f=std::getenv("BUDGET_CHILD_FILE")){childFile.open(f);childOutput=&childFile;}
    bool profile=std::getenv("BUDGET_PROFILE")!=nullptr;

    size_t onlyRoot=std::getenv("BUDGET_ROOT")?std::stoull(std::getenv("BUDGET_ROOT")):0;
    size_t rootsTested=0;
    bool found=false,timed=false;
    try{for(const auto&s:rs){
      
      ++rootIndex;checkTime();if(onlyRoot&&onlyRoot!=rootIndex)continue;
      if(targetInput){
        unsigned mask=0;
        for(int j=0;j<s.n;j++)for(size_t i=0;i<inputs.size();i++)if(s.ws[j].tt==inputs[i].tt)mask|=1u<<i;
        if(mask!=targetInput)continue;
      }

      U beforeCalls=calls,beforeCandidates=candidates;
      double beforeTime=elapsed();++rootsTested;
      bool r=run(K,budget,s);
      if(profile){
        unsigned inputMask=0;
        for(int j=0;j<s.n;j++)for(size_t i=0;i<inputs.size();i++)if(s.ws[j].tt==inputs[i].tt)inputMask|=1u<<i;
        std::cerr<<"root-profile {\"root_index\":"<<rootIndex<<",\"input_mask\":"<<inputMask
          <<",\"live_count\":"<<s.n<<",\"calls\":"<<calls-beforeCalls
          <<",\"candidates\":"<<candidates-beforeCandidates<<",\"seconds\":"<<elapsed()-beforeTime
          <<",\"found\":"<<(r?"true":"false")<<"}\n";
      }
      if(r){found=true;break;}
    }}
    catch(TimedOut&){timed=true;}
    std::cout<<"{\"cell\":"<<cell<<",\"K\":"<<K<<",\"budget\":"<<budget
      <<",\"strongZero\":"<<(strongZero?"true":"false")<<",\"found\":"<<(found?"true":"false")
      <<",\"timeout\":"<<(timed?"true":"false")<<",\"seconds\":"<<elapsed()
      <<",\"roots\":"<<rootTotal<<",\"roots_visited\":"<<rootIndex<<",\"roots_tested\":"<<rootsTested
      <<",\"root_filter\":"<<onlyRoot<<",\"input_filter\":"<<targetInput<<",\"calls\":"<<calls
      <<",\"candidates\":"<<candidates<<",\"memo_hits\":"<<memoHits<<",\"memo_size\":"<<memo.size()
      <<",\"guard\":"<<guard<<",\"binit\":"<<binit<<",\"calls_by_k\":[";
    for(int k=0;k<=K;k++){if(k)std::cout<<",";std::cout<<callsByK[k];}
    
    std::cout<<"],\"calls_by_budget\":[";
    for(int b=0;b<=budget;b++){if(b)std::cout<<",";std::cout<<callsByBudget[b];}
    std::cout<<"],\"rejected_por\":"<<rejectedPor<<",\"rejected_lane\":"<<rejectedLane
      <<",\"rejected_fresh\":"<<rejectedFresh<<",\"rejected_direction\":"<<rejectedDirection
      <<",\"conflict_masks\":"<<conflicts.size()<<",\"gates\":[";

    for(size_t i=0;i<solution.size();i++){
      const auto&g=solution[i];if(i)std::cout<<",";
      std::cout<<"[\""<<g.op<<"\","<<g.a<<","<<g.b<<","<<g.z<<"]";
    }
    
    std::cout<<"]}\n";
    if(const char*f=std::getenv("BUDGET_CONFLICT_FILE")){
      std::ofstream out(f);
      for(const auto&[mask,count]:conflicts){
        out<<count;
        for(size_t j=0;j<lanes.size();j++)if((mask[j/64]>>(j%64))&1)out<<" "<<j;
        out<<"\n";
      }
    }

  }
};
int main(int argc,char**argv){
  if(argc<7){std::cerr<<"usage: budget_search MASK K BUDGET STRONG_ZERO SECONDS MAX_MEMO [MASK:LOWER ...]\n";return 2;}
  Search s;s.cell=std::stoull(argv[1]);s.K=std::stoi(argv[2]);s.budget=std::stoi(argv[3]);
  s.strongZero=std::stoi(argv[4]);s.timeout=std::stod(argv[5]);s.maxMemo=std::stoull(argv[6]);
  for(int i=7;i<argc;i++){std::string a=argv[i];auto q=a.find(':');
    s.lanes.push_back({std::stoull(a.substr(0,q)),std::stoi(a.substr(q+1))});}
  if(s.lanes.size()>192||s.K>14||s.K<0||s.budget<0){std::cerr<<"unsupported parameters\n";return 2;}
  s.execute();
}

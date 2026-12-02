"""Generate an equivalent bit-sliced lane implementation for research timing.

For every valid old packed lane, the six-bit value is 32 + spare.  A binary
child decreases spare exactly on c(z) minus (c(a) intersect c(b)); the latter
intersection is a subset of c(z), because two constant operands give a
constant result.  No lane borrows across a six-bit boundary before rejection.
This encoding packs up to 192 independent nonnegative spare counters into
four bitplanes.  It does not add or remove a pruning condition.
"""
from pathlib import Path

s = Path('budget_search.cpp').read_text()

def change(old, new):
    global s
    if old not in s:
        raise RuntimeError('missing replacement: ' + old[:100])
    s = s.replace(old, new)

change('struct W { U tt=0,a=0,b=0,c=0; Bits lo,hi,s0,s1; };', r'''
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
  bool valid=true;
  Spare minus(Flat m)const{
    Spare q=*this;
    for(int i=0;i<4;i++){q.p[i]=p[i]^m;m=m&~p[i];}
    q.valid=valid&&!m.any();return q;
  }
};
struct W { U tt=0;Flat a,b,c;Bits lo,hi,s0,s1; };
''')
change('U ls=0,pz=0;', 'U ls=0; Spare pz;')
change('bool laneOK(U pz) const{return (pz&guard)==guard;}',
       'bool laneOK(const Spare& pz) const{return pz.valid;}')
change('std::vector<std::array<U,3>> wires;', 'std::vector<std::array<U,7>> wires;')
change('wires.push_back({s.ws[i].tt,s.ws[i].a,s.ws[i].b});',
       'wires.push_back({s.ws[i].tt,s.ws[i].a.v[0],s.ws[i].a.v[1],s.ws[i].a.v[2],s.ws[i].b.v[0],s.ws[i].b.v[1],s.ws[i].b.v[2]});')
change('add(k);add(b);add(s.ls);add(s.pz);',
       'add(k);add(b);add(s.ls);for(const auto&p:s.pz.p)for(U x:p.v)add(x);')
change('for(const auto&w:wires){add(w[0]);add(w[1]);add(w[2]);}',
       'for(const auto&w:wires)for(U x:w)add(x);')
change('bool keepI,bool keepJ,U pz)', 'bool keepI,bool keepJ,const Spare& pz)')
change('U pz0=sub(s.pz+(a.c&bb.c),z.c);',
       'Spare pz0=s.pz.minus(z.c&~(a.c&bb.c));')
change('U pza=sub(pz0,a.c),pzb=sub(pz0,bb.c),pzab=sub(pza,bb.c);',
       'Spare pza=pz0.minus(a.c),pzb=pz0.minus(bb.c),pzab=pza.minus(bb.c);')
change('U pz0=sub(s.pz,a.c);', 'Spare pz0=s.pz.minus(a.c);')
change('U pza=sub(pz0,a.c);', 'Spare pza=pz0.minus(a.c);')
change('w.a|=U(1)<<(6*i);', 'w.a.set(i);')
change('w.b|=U(1)<<(6*i);', 'w.b.set(i);')
change('State s;U sc=0;', 'State s;')
change('s.ws[s.n++]=inputs[i];sc+=inputs[i].c;', 's.ws[s.n++]=inputs[i];')
change('s.pz=sub(binit,sc);', '''
      for(size_t j=0;j<lanes.size();j++){
        int spare=K-lanes[j].second;
        for(int i=0;i<s.n;i++)spare-=s.ws[i].c.test(j);
        if(spare<0){s.pz.valid=false;break;}
        for(int bit=0;bit<4;bit++)if((spare>>bit)&1)s.pz.p[bit].set(j);
      }
''')
change('guard|=U(32)<<(6*i);binit|=U(32+K-lanes[i].second)<<(6*i);',
       'if(lanes[i].second>K+1||K-lanes[i].second>=16)throw std::runtime_error("lane range");')
change('s.lanes.size()>9', 's.lanes.size()>192')
Path('budget_search_many.cpp').write_text(s)

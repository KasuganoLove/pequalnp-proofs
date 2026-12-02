import json,itertools
from pathlib import Path
P=Path('.')
xs=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
TARGET=13341038215
p=json.load(open('synth-critical-six-projections.json'))
J=2007;N=766771245

def av(I,M):return{x&M for i,x in enumerate(xs)if I>>i&1 and x&M not in(0,M)}
def sw(w,a,b):return w if(w>>a&1)==(w>>b&1)else w^(1<<a)^(1<<b)
def apply(swaps,w):
 for a,b in reversed(swaps):w=sw(w,a,b)
 return w

def make_swaps(pi):
 loc=list(range(36));ops=[]
 for i in range(36):
  a,b=loc[i],pi[i]
  if a==b:continue
  ops.append((a,b));loc=[b if x==a else a if x==b else x for x in loc]
 assert loc==pi
 return list(reversed(ops))

def find(I,M):
 rs=[r for r in range(6)if M>>(6*r)&63]
 rt=[r for r in range(6)if N>>(6*r)&63]
 cs=[c for c in range(6)if any(M>>(6*r+c)&1 for r in range(6))]
 ct=[c for c in range(6)if any(N>>(6*r+c)&1 for r in range(6))]
 best=None
 for rp in itertools.permutations(rt):
  rm=dict(zip(rs,rp));rm.update(zip([r for r in range(6)if r not in rs],[r for r in range(6)if r not in rt]))
  for cp in itertools.permutations(ct):
   cm=dict(zip(cs,cp));cm.update(zip([c for c in range(6)if c not in cs],[c for c in range(6)if c not in ct]))
   active={i for i in range(36)if M>>i&1}
   dest={rm[i//6]*6+cm[i%6]for i in active}
   pi=list(range(36))
   for i in active:pi[i]=rm[i//6]*6+cm[i%6]
   for start in active-dest:
    end=start
    while end in active:end=pi[end]
    pi[end]=start
   assert sorted(pi)==list(range(36))
   swaps=make_swaps(pi)
   if apply(swaps,M)!=N or apply(swaps,TARGET&M)!=TARGET&N:continue
   va={apply(swaps,x)for x in av(I,M)};vb=av(J,N)
   if va<=vb and(best is None or len(swaps)<len(best['swaps'])):best=dict(swaps=swaps,row_map=[rm[r]for r in range(6)],column_map=[cm[c]for c in range(6)],av_source=sorted(av(I,M)),av_target=sorted(vb),mapped_av=sorted(va),av_equal=va==vb)
 if best is not None:return best
 raise RuntimeError((I,M))
transports=[]
for c in p['certificates']:
 t=find(c['available_input_mask'],c['M']);t.update(id=c['id'],M=c['M'],I=c['available_input_mask'],K=c['K'],budget=1,to_M=N,to_I=J,source_id='env_I2007_766771245_k8')
 transports.append(t);print(t['id'],'swaps',len(t['swaps']),'equal',t['av_equal'])
d=dict(status='native transport equalities verified; Lean by decide still required',source_id='env_I2007_766771245_k8',source_manifest='env-pruned-restricted-dag.json',transports=transports,root_projection_mapping=p['mapping'],remaining_direct_roots=[3,6],remaining_direct_calls=18033)
Path('synth-critical-six-transports.json').write_text(json.dumps(d,indent=2)+'\n')

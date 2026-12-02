from pathlib import Path
import json,os,subprocess,hashlib,re
P=Path(__file__).resolve().parent
main=json.load(open(P/'official3927-direct-dag.json'))['main']
I,M,K,B=main['I'],main['M'],main['K'],main['budget']
ls=[(x['M'],x['lower'])for x in main['lanes']]
xs=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
inputs=[x for i,x in enumerate(xs)if I>>i&1];T=13341038215&M
cmd=[str(P/'env-budget-input-tree'),str(M),str(K),str(B),'1','5','0']+[f'{m}:{l}'for m,l in ls]
env=dict(os.environ,BUDGET_ALLOWED_INPUTS=str(I),BUDGET_TREE_FILE=str(P/'I3927Precompute-native.jsonl'),BUDGET_TREE_DEPTH='0')
for key in ['BUDGET_ROOT','BUDGET_EXACT_FROM','BUDGET_PROFILE']:env.pop(key,None)
r=subprocess.run(cmd,capture_output=True,text=True,env=env,check=True,timeout=10)
rec=json.loads(r.stdout);assert not rec['found']and not rec['timeout']
assert(rec['calls'],rec['candidates'],rec['roots'])==(4524,74050,1)
roots=[json.loads(l)for l in (P/'I3927Precompute-native.jsonl').read_text().splitlines()]
pairs=[(p,q)for p in range(36)if T>>p&1 for q in range(36)if (M^T)>>q&1]
m60=(1<<len(pairs))-1;guard=sum(32<<(6*i)for i in range(len(ls)));binit=sum((32+K-l)<<(6*i)for i,(_,l)in enumerate(ls))
def wire(t):
 lo=sum((t>>p&1)<<i for i,(p,q)in enumerate(pairs));hi=sum((t>>q&1)<<i for i,(p,q)in enumerate(pairs));s1=lo^hi;s0=lo&s1
 a=sum(int(t&m==0)<<(6*i)for i,(m,l)in enumerate(ls));b=sum(int(t&m==m)<<(6*i)for i,(m,l)in enumerate(ls));return[t,lo,hi,s0,s1,a,b,a|b]
def nat(n):
 if n<(1<<64):return str(n)
 return f'(Nat.shiftLeft {nat(n>>64)} 64 + {n&((1<<64)-1)})'
rootvalues=[]
for r in roots:
 ws=[wire(t)for t in r['tt']];pz=binit-sum(w[-1]for w in ws)
 rootvalues.append(dict(ls=r['ls'],pz=pz,ws=ws))
rootlit='['+','.join('⟨'+str(v['ls'])+','+nat(v['pz'])+',['+','.join('⟨'+','.join(nat(n)for n in w)+'⟩'for w in v['ws'])+']⟩'for v in rootvalues)+']'
setup=f'''open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def inputs : List Nat := {inputs}
def cell : Nat := {M}
def gateCount : Nat := {K}
def notBudget : Nat := {B}
def lanes : List (Nat × Nat) := [{','.join(f'({m},{l})'for m,l in ls)}]
'''
a='import BudgetInputNode\n\nnamespace PEqualNP.Research.I3927PrecomputeA\n'+setup+'''
theorem refuted : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  decide +kernel

end PEqualNP.Research.I3927PrecomputeA
'''
b='import BudgetInputNode\n\nnamespace PEqualNP.Research.I3927PrecomputeB\n'+setup+f'''
deriving instance DecidableEq for W
deriving instance DecidableEq for St

def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def dynamicM60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def dynamicGuard : Nat := packedGuard lanes.length
def dynamicRoots : List St := rootsNI inputs cell target gateCount lanes

def fixedM60 : Nat := {nat(m60)}
def fixedGuard : Nat := {nat(guard)}
def fixedRoots : List St := {rootlit}

theorem m60_checked : dynamicM60 = fixedM60 := by decide +kernel
theorem guard_checked : dynamicGuard = fixedGuard := by decide +kernel
theorem roots_checked : dynamicRoots = fixedRoots := by decide +kernel

def dynamicRefuted (s : St) : Bool :=
  Bool.not (noptN true cell target ngoal dynamicM60 dynamicGuard
    gateCount notBudget s.ls s.pz s.ws)
def fixedRefuted (s : St) : Bool :=
  Bool.not (noptN true cell target ngoal fixedM60 fixedGuard
    gateCount notBudget s.ls s.pz s.ws)

theorem fixed_search : fixedRoots.all fixedRefuted = true := by
  decide +kernel

theorem predicate_checked : dynamicRefuted = fixedRefuted := by
  funext s
  exact congrArg₂
    (fun mc gd => Bool.not (noptN true cell target ngoal mc gd
      gateCount notBudget s.ls s.pz s.ws)) m60_checked guard_checked

theorem dynamic_search : dynamicRoots.all dynamicRefuted = true :=
  (congrArg₂ (fun rs f => List.all rs f) roots_checked predicate_checked).trans fixed_search

theorem runNodeNI_of_parts (I : List Nat) (M K b : Nat) (L : List (Nat × Nat))
    (hc : checkNodeI I M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M))
      (2 ^ (mkPairs M (TARGET_FULL &&& M) (List.range NM)).length - 1)
      (packedGuard L.length) (packedBInit K L) K L
      (mkInpwI I M (TARGET_FULL &&& M) L) = true)
    (hs : (rootsNI I M (TARGET_FULL &&& M) K L).all (fun s =>
      Bool.not (noptN true M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M))
        (2 ^ (mkPairs M (TARGET_FULL &&& M) (List.range NM)).length - 1)
        (packedGuard L.length) K b s.ls s.pz s.ws)) = true) :
    runNodeNI true I M K b L = true := by
  unfold runNodeNI
  simp only [Bool.and_eq_true]\n  exact ⟨hc,hs⟩

theorem node_checked : checkNodeI inputs cell target ngoal dynamicM60 dynamicGuard
    (packedBInit gateCount lanes) gateCount lanes
    (mkInpwI inputs cell target lanes) = true := by
  decide +kernel

theorem refuted : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  apply runNodeNI_of_parts inputs cell gateCount notBudget lanes node_checked
  exact dynamic_search

end PEqualNP.Research.I3927PrecomputeB
'''
# No large opaque numeral is smuggled into the source; every decimal token fits 20 digits.
for name,src in [('I3927PrecomputeA',a),('I3927PrecomputeB',b)]:
 assert max(map(len,re.findall(r'\d+',src)))<=20
 (P/(name+'.lean')).write_text(src)
manifest=dict(status='generated_not_yet_Lean',native=rec,parameters=dict(I=I,M=M,K=K,budget=B,lanes=ls,pair_count=len(pairs),m60_bits=m60.bit_length(),guard_bits=guard.bit_length()),literal_roots=rootvalues,variants=[dict(module=n,bytes=len(s.encode()),sha256=hashlib.sha256(s.encode()).hexdigest())for n,s in [('I3927PrecomputeA',a),('I3927PrecomputeB',b)]])
(P/'I3927Precompute-plan.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:v for k,v in manifest.items()if k!='literal_roots'}))

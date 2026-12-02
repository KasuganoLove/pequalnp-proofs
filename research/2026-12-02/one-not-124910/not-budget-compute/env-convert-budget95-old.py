#!/usr/bin/env python3
"""Recheck old unrestricted recipes as I4095/B1 bounds; preserve main lanes."""
import json
import os
from pathlib import Path
import subprocess
import time

P=Path(__file__).resolve().parent
d=json.loads((P/'budget95-pruned-dag.json').read_text())
old=json.loads((P/'nodes.json').read_text())[:-1]
by_name={n['name']:n for n in old}
by_pair={(n['M'],n['K']+1):n['name'] for n in old}
seeds=[x['source'] for x in d['checked_global_refs']]
order=[];seen=set()


def visit(key):
    if key in seen:return
    seen.add(key)
    for m,b in by_name[key]['lanes']:visit(by_pair[(m,b)])
    order.append(key)


for key in seeds:visit(key)
env=os.environ.copy()
for k in ['BUDGET_ROOT','BUDGET_PROFILE','BUDGET_EXACT_FROM']:env.pop(k,None)
env['BUDGET_ALLOWED_INPUTS']='4095'
start=time.monotonic();trials=0;converted={}


def run(M,K,lanes):
    global trials
    trials+=1
    cmd=[str(P/'budget_search_allowed'),str(M),str(K),'1','1','.5','0']
    cmd += [f"{x['M']}:{x['lower']}" for x in lanes]
    p=subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=2)
    if p.returncode:return None
    r=json.loads(p.stdout)
    return r if not r['found'] and not r['timeout'] else None


def cid(key):return 'budget95_original_'+key


for key in order:
    n=by_name[key]
    lanes=[dict(M=m,lower=b,id=cid(by_pair[(m,b)])) for m,b in n['lanes']]
    receipt=run(n['M'],n['K'],lanes)
    if receipt is None:raise RuntimeError('old recipe not fully refuted within 0.5s: '+key)
    sig=tuple(receipt[x] for x in ['calls','candidates','roots'])
    original=lanes[:]
    for item in original:
        test=[x for x in lanes if x['id']!=item['id']]
        r=run(n['M'],n['K'],test)
        if r is not None and tuple(r[x] for x in ['calls','candidates','roots'])==sig:
            lanes=test;receipt=r
    converted[cid(key)]=dict(id=cid(key),I=4095,available_input_mask=4095,
       M=n['M'],target=n['target'],K=n['K'],budget=1,strongZero=True,
       lanes=lanes,dependencies=[x['id'] for x in lanes],native_calls=receipt['calls'],
       native_candidates=receipt['candidates'],native_roots=receipt['roots'],
       numeric_proof_status='native_rechecked_with_budget1',native_receipt=receipt,
       original_recipe=key)
    print(json.dumps(dict(old=key,calls=receipt['calls'],lanes=len(lanes),original_lanes=len(original))),flush=True)

idmap={x['id']:cid(x['source']) for x in d['checked_global_refs']}
all_nodes={n['id']:dict(n) for n in d['new_nodes']}
all_nodes.update(converted)
for n in [d['main'],*all_nodes.values()]:
    n['dependencies']=[idmap.get(x,x) for x in n['dependencies']]
    n['lanes']=[dict(x,id=idmap.get(x['id'],x['id'])) for x in n['lanes']]
reachable=set();ordered=[]


def add(key):
    if key in reachable:return
    reachable.add(key)
    for dep in all_nodes[key]['dependencies']:add(dep)
    ordered.append(all_nodes[key])


for key in d['main']['dependencies']:add(key)
d['new_nodes']=ordered
d['checked_global_refs']=[]
d['status']='self_contained_budget1_DAG_native_only'
d['old_recipe_conversion']=dict(seeds=seeds,closure_before_pruning=len(order),
    retained_converted=sum('original_recipe' in n for n in ordered),trials=trials,
    seconds=time.monotonic()-start)
d['total_new_calls']=d['main']['native_receipt']['calls']+sum(n['native_calls'] for n in ordered)
(P/'env-budget95-selfcontained-dag.json').write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps(dict(done=True,new_nodes=len(ordered),old_refs=0,
    total_calls=d['total_new_calls'],max_sub_calls=max(n['native_calls'] for n in ordered),
    seconds=time.monotonic()-start)),flush=True)

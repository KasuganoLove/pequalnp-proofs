#!/usr/bin/env python3
"""Remove unused native lanes while preserving calls/candidates/root count."""
import json
import os
from pathlib import Path
import subprocess
import time

P=Path(__file__).resolve().parent
d=json.loads((P/'env-frozen-restricted-dag.json').read_text())
nodes={x['id']:dict(x) for x in d['new_nodes']}
globals_={x['id']:x for x in d['checked_global_refs']}
env=os.environ.copy()
for key in ['BUDGET_ROOT','BUDGET_PROFILE','BUDGET_EXACT_FROM']:
    env.pop(key,None)
env['BUDGET_ALLOWED_INPUTS']='2007'
start=time.monotonic()
trials=0


def probe(M,K,ls):
    global trials
    trials+=1
    cmd=[str(P/'budget_search_allowed'),str(M),str(K),'1','1','.5','0']
    cmd += [f"{x['M']}:{x['lower']}" for x in ls]
    r=subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=2)
    if r.returncode:
        return None
    x=json.loads(r.stdout.strip().splitlines()[-1])
    return x if not x['found'] and not x['timeout'] else None


def prune(node,label):
    old=node['native_receipt']
    oldsig=tuple(old[x] for x in ['calls','candidates','roots'])
    ls=list(node['lanes'])
    oldn=len(ls)
    # Earlier small bounds are usually dominated by later stronger bounds.
    for item in sorted(ls,key=lambda x:(x['lower'],x['M'].bit_count(),x['M'])):
        if time.monotonic()-start > 52:
            break
        test=[x for x in ls if x['id']!=item['id']]
        r=probe(node['M'],node['K'],test)
        if r is not None and tuple(r[x] for x in ['calls','candidates','roots'])==oldsig:
            ls=test
            old=r
    node['lanes']=ls
    node['dependencies']=[x['id'] for x in ls]
    node['native_receipt']=old
    node['native_calls']=old['calls']
    node['native_candidates']=old['candidates']
    node['native_roots']=old['roots']
    print(json.dumps(dict(node=label,lanes_before=oldn,lanes_after=len(ls),calls=old['calls'])),flush=True)


def closure():
    todo=list(d['main']['dependencies'])
    seen=set()
    while todo:
        k=todo.pop()
        if k in seen or k not in nodes:
            continue
        seen.add(k)
        todo+=nodes[k]['dependencies']
    return seen


prune(d['main'],'main')
done=set()
while True:
    pending=closure()-done
    if not pending or time.monotonic()-start > 52:
        break
    key=max(pending,key=lambda k:(nodes[k]['M'].bit_count(),nodes[k]['M'],nodes[k]['K']))
    prune(nodes[key],key)
    done.add(key)
reach=closure()
d['new_nodes']=[nodes[k] for k in sorted(reach,key=lambda k:(nodes[k]['M'].bit_count(),nodes[k]['M'],nodes[k]['K']))]
refs=set(d['main']['dependencies'])
for n in d['new_nodes']:
    refs.update(n['dependencies'])
d['checked_global_refs']=[globals_[k] for k in sorted(refs) if k in globals_]
d['status']='frozen_pruned_native_DAG_not_yet_Lean'
d['prune_seconds']=time.monotonic()-start
d['prune_trials']=trials
d['total_new_calls']=d['main']['native_calls']+sum(n['native_calls'] for n in d['new_nodes'])
(P/'env-pruned-restricted-dag.json').write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps(dict(done=True,seconds=d['prune_seconds'],trials=trials,
                      new_nodes=len(d['new_nodes']),old_refs=len(d['checked_global_refs']),
                      main_lanes=len(d['main']['lanes']),main_calls=d['main']['native_calls'],
                      total_calls=d['total_new_calls'])),flush=True)

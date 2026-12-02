#!/usr/bin/env python3
"""Remove unused native lanes while preserving calls/candidates/root count."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

P=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--probes',type=Path,required=True)
ap.add_argument('--main-results',type=Path)
ap.add_argument('--main-index',type=int,default=0)
ap.add_argument('--output',type=Path,required=True)
ap.add_argument('--seconds',type=float,default=100)
args=ap.parse_args()
raw=json.loads(args.probes.read_text())
I=raw['available_input_mask']
main=(json.loads(args.main_results.read_text())[args.main_index] if args.main_results else raw['best'])
assert main and main.get('found') is False and not main.get('timeout')
mainM=main.get('M',main.get('cell'))
mainK=main.get('K',main.get('requested_K'))
new=[]
for x in raw['derived']:
 r=raw['runs'][x['run_index']]
 assert r.get('found') is False and not r.get('timeout')
 new.append(dict(id=x['id'],I=I,available_input_mask=I,M=x['M'],target=13341038215&x['M'],K=x['lower']-1,budget=1,strongZero=True,lanes=x['lanes'],dependencies=x['dependencies'],native_calls=r['calls'],native_candidates=r['candidates'],native_roots=r['roots'],numeric_proof_status='native_only',native_receipt=r))
d=dict(status='native_only',available_input_mask=I,target_M=mainM,target_K=mainK,budget=1,
 main=dict(I=I,M=mainM,target=13341038215&mainM,K=mainK,budget=1,lanes=main['lanes'],dependencies=[x['id'] for x in main['lanes']],native_receipt=main,native_calls=main['calls'],native_candidates=main['candidates'],native_roots=main['roots']),
 new_nodes=new,checked_global_refs=raw['base'])
nodes={x['id']:dict(x) for x in d['new_nodes']}
globals_={x['id']:x for x in d['checked_global_refs']}
env=os.environ.copy()
for key in ['BUDGET_ROOT','BUDGET_PROFILE','BUDGET_EXACT_FROM']:
    env.pop(key,None)
env['BUDGET_ALLOWED_INPUTS']=str(I)
start=time.monotonic()
trials=0


def probe(M,K,ls):
    global trials
    trials+=1
    cmd=[str(P/'budget_search_allowed_wide'),str(M),str(K),'1','1','2','0']
    cmd += [f"{x['M']}:{x['lower']}" for x in ls]
    r=subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=4)
    if r.returncode:
        return None
    x=json.loads(r.stdout.strip().splitlines()[-1])
    return x if not x['found'] and not x['timeout'] else None


def prune(node,label):
    old=node['native_receipt']
    oldsig=tuple(old[x] for x in ['calls','candidates','roots'])
    ls=list(node['lanes'])
    oldn=len(ls)
    ls.sort(key=lambda x:(x['lower'],x['M'].bit_count(),x['M']))
    chunk=max(1,len(ls)//2)
    while chunk>=1 and time.monotonic()-start < args.seconds:
        idx=0
        while idx<len(ls) and time.monotonic()-start < args.seconds:
            test=ls[:idx]+ls[idx+chunk:]
            r=probe(node['M'],node['K'],test)
            if r is not None and tuple(r[x] for x in ['calls','candidates','roots'])==oldsig:
                ls=test
                old=r
            else:
                idx+=chunk
        if chunk==1: break
        chunk=max(1,chunk//2)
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


# Main lane order is intentionally fixed for existing root-state certificates.
done=set()
while True:
    pending=closure()-done
    if not pending or time.monotonic()-start > args.seconds:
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
d['pending_pruning']=sorted(reach-done)
d['prune_seconds']=time.monotonic()-start
d['prune_trials']=trials
d['total_new_calls']=d['main']['native_calls']+sum(n['native_calls'] for n in d['new_nodes'])
args.output.write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps(dict(done=True,seconds=d['prune_seconds'],trials=trials,
                      new_nodes=len(d['new_nodes']),old_refs=len(d['checked_global_refs']),
                      main_lanes=len(d['main']['lanes']),main_calls=d['main']['native_calls'],
                      total_calls=d['total_new_calls'])),flush=True)

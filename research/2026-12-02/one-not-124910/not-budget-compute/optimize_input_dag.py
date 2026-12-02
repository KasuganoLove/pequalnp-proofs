#!/usr/bin/env python3
"""Bounded native planning only; every result is restricted to input mask 2007."""
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess
import time

P = Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--input-mask',type=int,required=True)
ap.add_argument('--cell',type=int,required=True)
ap.add_argument('--k',type=int,required=True)
ap.add_argument('--tag',required=True)
ap.add_argument('--seconds',type=float,default=52)
args=ap.parse_args()
INPUT_MASK=args.input_mask
MAIN=args.cell
KMAIN=args.k
T = 13341038215
env = os.environ.copy()
for key in ['BUDGET_ROOT','BUDGET_PROFILE','BUDGET_EXACT_FROM']:
    env.pop(key, None)
env['BUDGET_ALLOWED_INPUTS'] = str(INPUT_MASK)
base_list = json.loads((P/'mirrored-old-lanes.json').read_text())
base = {}
for x in base_list:
    if x['M'] & MAIN == x['M']:
        if x['M'] not in base or x['lower'] > base[x['M']]['lower']:
            base[x['M']] = dict(x, id=('mirror_' if x['mirrored'] else '')+x['source'], kind='checked_global')
known = dict(base)
derived = {}
runs = []
main_runs = []
started = time.monotonic()


def hints(M, K, table):
    return [dict(v) for m,v in table.items()
            if m != M and m & M == m and v['lower'] <= K+1 and K-v['lower'] < 16]


def probe(M, K, lanes, cap=.25):
    cmd = [str(P/'budget_search_allowed_wide'),str(M),str(K),'1','1',str(cap),'0']
    cmd += [f"{x['M']}:{x['lower']}" for x in lanes]
    wall = time.monotonic()
    try:
        r = subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=max(2,cap+1))
        d = json.loads(r.stdout.strip().splitlines()[-1]) if r.returncode == 0 else {}
    except subprocess.TimeoutExpired:
        d = {'timeout':True,'found':False,'external_timeout':True}
        r = None
    d.update(M=M, requested_K=K, available_input_mask=INPUT_MASK,
             lane_ids=[x['id'] for x in lanes],
             lanes=[{'M':x['M'],'lower':x['lower'],'id':x['id']} for x in lanes],
             wall_seconds=time.monotonic()-wall,
             command=cmd, exit_code=None if r is None else r.returncode)
    if not d or 'calls' not in d:
        d['error'] = '' if r is None else r.stderr[-1000:]
    return d


def main_check(label):
    r = probe(MAIN,KMAIN,hints(MAIN,KMAIN,known),.5)
    r['label'] = label
    main_runs.append(r)
    print(json.dumps({'stage':label,'main_calls':r.get('calls'),'found':r.get('found'),
                      'timeout':r.get('timeout'),'derived':len(derived)}),flush=True)
    return r


baseline = main_check('baseline_old_mirror')
candidates = set(m for m in base if m != MAIN)
for nr in range(3,7):
    for rs in itertools.combinations(range(6),nr):
        rm = sum(63 << (6*r) for r in rs)
        for nc in range(3,7):
            for cs in itertools.combinations(range(6),nc):
                cm = sum(1 << (6*r+c) for r in range(6) for c in cs)
                m = MAIN & rm & cm
                if m != MAIN and T&m not in (0,m):
                    candidates.add(m)
candidates = sorted(candidates,key=lambda m:(m.bit_count(),m))
print(json.dumps({'candidate_count':len(candidates),'base_count':len(base)}),flush=True)
last_main = baseline
for ordinal,M in enumerate(candidates):
    if time.monotonic()-started > args.seconds:
        break
    if M in known:
        startK = known[M]['lower']
    else:
        subs = [x['lower'] for m,x in known.items() if m != M and m&M == m]
        startK = min(KMAIN,max(subs,default=2))
    for K in range(startK,KMAIN+1):
        if time.monotonic()-started > args.seconds:
            break
        ls = hints(M,K,known)
        r = probe(M,K,ls)
        r['candidate_ordinal'] = ordinal
        runs.append(r)
        if r.get('timeout') or r.get('found') is not False or 'calls' not in r:
            break
        if r['calls'] > 5000:
            break
        key = f'{args.tag}_I{INPUT_MASK}_{M}_k{K}'
        node = dict(M=M,lower=K+1,id=key,kind='restricted_native',
                    calls=r['calls'],candidates=r['candidates'],
                    dependencies=r['lane_ids'],lanes=r['lanes'],run_index=len(runs)-1)
        derived[key] = node
        known[M] = node
    if len(derived) and ordinal % 12 == 0:
        last_main = main_check('after_candidate_'+str(ordinal))
        if last_main.get('found') is False and not last_main.get('timeout') and last_main.get('calls',10**9) <= 1000:
            break

last_main = main_check('final_all_cheap_derived')
# Individual derived hints reveal which inexpensive bounds actually help the
# main problem without making unrelated new certificates prerequisites.
individual = []
for node in sorted(derived.values(),key=lambda x:(x['calls'], -x['lower'])):
    if time.monotonic()-started > args.seconds+7:
        break
    ls = hints(MAIN,KMAIN,base)
    ls = [x for x in ls if x['M'] != node['M']]
    if node['lower'] <= KMAIN+1:
        ls.append(node)
    r = probe(MAIN,KMAIN,ls,.25)
    r['extra_id'] = node['id']
    individual.append(r)

def dependency_closure(ids):
    seen = set()
    todo = list(ids)
    while todo:
        key = todo.pop()
        if key in seen or key not in derived:
            continue
        seen.add(key)
        todo += derived[key]['dependencies']
    return sorted(seen)

for r in main_runs+individual:
    closure = dependency_closure(r['lane_ids'])
    r['derived_closure'] = closure
    r['derived_proof_calls'] = sum(derived[x]['calls'] for x in closure)
    r['estimated_total_new_calls'] = r.get('calls',0)+r['derived_proof_calls']
complete = [r for r in main_runs+individual if r.get('found') is False and not r.get('timeout') and 'calls' in r]
best = min(complete,key=lambda r:r['estimated_total_new_calls']) if complete else None
output = dict(scope=f'native planning; no Lean proof; input set restricted to mask {INPUT_MASK}',
              main_cell=MAIN,K=KMAIN,budget=1,available_input_mask=INPUT_MASK,
              seconds=time.monotonic()-started,candidate_count=len(candidates),
              base=list(base.values()),derived=list(derived.values()),runs=runs,
              main_runs=main_runs,individual_main_runs=individual,best=best)
(P/(args.tag+'-dag-probes.json')).write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps({'done':True,'seconds':output['seconds'],'probes':len(runs),
                  'derived':len(derived),'best_calls':None if best is None else best['calls'],
                  'best_total_new_calls':None if best is None else best['estimated_total_new_calls'],
                  'best_extra':None if best is None else best.get('extra_id')}),flush=True)

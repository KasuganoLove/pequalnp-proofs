#!/usr/bin/env python3
"""Replay only referenced old recipes at the same fixed inputs and NOT budget.

This writes native planning data, not Lean proofs.  The main lanes keep their
exact masks, bounds and order; only their dependency names can change.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import time

P = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--dag', type=Path, required=True)
ap.add_argument('--output-probes', type=Path, required=True)
ap.add_argument('--prefix', required=True)
args = ap.parse_args()
d = json.loads(args.dag.read_text())
I = d['available_input_mask']
old = json.loads((P/'nodes.json').read_text())
byname = {x['name']:x for x in old}
bypair = {(x['M'],x['K']+1):x for x in old}
nodes = list(d['new_nodes'])
existing = {(x['M'],x['K']):x for x in nodes}
env = os.environ.copy()
env['BUDGET_ALLOWED_INPUTS'] = str(I)
for key in ['BUDGET_ROOT','BUDGET_PROFILE','BUDGET_EXACT_FROM']:
    env.pop(key,None)
start = time.monotonic()
converted = []


def swap(mask):
    a, b = 63 << 18, 63 << 30
    return (mask & ~(a | b)) | ((mask & a) << 12) | ((mask & b) >> 12)


def get(name, mirrored):
    oldnode = byname[name]
    M = swap(oldnode['M']) if mirrored else oldnode['M']
    key = (M,oldnode['K'])
    if key in existing:
        return existing[key]
    lanes = []
    for m, lower in oldnode['lanes']:
        child = get(bypair[(m,lower)]['name'],mirrored)
        lanes.append(dict(M=swap(m) if mirrored else m,lower=lower,id=child['id']))
    cmd = [str(P/'budget_search_allowed_wide'),str(M),str(oldnode['K']),'1','1','1','0']
    cmd += [f"{x['M']}:{x['lower']}" for x in lanes]
    run = subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=3)
    if run.returncode:
        raise RuntimeError((name,mirrored,run.stderr))
    r = json.loads(run.stdout)
    if r['found'] is not False or r['timeout']:
        raise RuntimeError((name,mirrored,r))
    node = dict(id=args.prefix+('_mirror_' if mirrored else '_')+name,
                I=I,available_input_mask=I,M=M,target=13341038215&M,
                K=oldnode['K'],budget=1,strongZero=True,
                lanes=lanes,dependencies=[x['id'] for x in lanes],
                native_calls=r['calls'],native_candidates=r['candidates'],native_roots=r['roots'],
                native_receipt=r,numeric_proof_status='native_only',
                source_old_node=name,source_old_mirrored=mirrored)
    existing[key] = node
    nodes.append(node)
    converted.append(node)
    return node


renames = {}
for ref in d['checked_global_refs']:
    node = get(ref['source'],ref['mirrored'])
    assert node['M'] == ref['M'] and node['K'] == ref['lower']-1
    renames[ref['id']] = node['id']
for node in [d['main']] + nodes:
    node['dependencies'] = [renames.get(x,x) for x in node['dependencies']]
    for lane in node['lanes']:
        lane['id'] = renames.get(lane['id'],lane['id'])
runs, derived = [], []
for node in nodes:
    receipt = dict(node['native_receipt'])
    receipt.update(M=node['M'],requested_K=node['K'],available_input_mask=I,
                   lanes=node['lanes'],lane_ids=node['dependencies'])
    index = len(runs)
    runs.append(receipt)
    derived.append(dict(M=node['M'],lower=node['K']+1,id=node['id'],kind='restricted_native',
                        calls=receipt['calls'],candidates=receipt['candidates'],
                        dependencies=node['dependencies'],lanes=node['lanes'],run_index=index))
best = dict(d['main']['native_receipt'])
best.update(M=d['main']['M'],requested_K=d['main']['K'],
            lanes=d['main']['lanes'],lane_ids=d['main']['dependencies'])
output = dict(scope='same-input budget1 replay; main lane order unchanged; native only',
              available_input_mask=I,main_cell=d['target_M'],K=d['target_K'],budget=1,
              base=[],derived=derived,runs=runs,best=best,
              source_dag=str(args.dag.resolve()),old_reference_renames=renames)
args.output_probes.write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps(dict(output=str(args.output_probes),seconds=time.monotonic()-start,
                      available_input_mask=I,converted_nodes=len(converted),
                      converted_calls=sum(x['native_calls'] for x in converted),
                      all_nodes=len(nodes),main_calls=best['calls'],
                      proper_calls_before_prune=sum(x['native_calls'] for x in nodes),
                      main_lanes=len(best['lanes']))))

#!/usr/bin/env python3
"""Serial Lean builds for a complete generated input-chunk manifest."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent.parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('manifest',type=Path)
ap.add_argument('--timeout',type=int,default=90)
ap.add_argument('--resume',action='store_true')
a=ap.parse_args()
manifest=a.manifest.resolve()
plan=json.loads(manifest.read_text())
if not plan['plan_complete']:
    ap.error('incomplete plan: pending states must be resolved before building')
out=manifest.parent
receipt_path=out/'compile-receipts.json'
old=json.loads(receipt_path.read_text()) if a.resume and receipt_path.exists() else []
by_name={x['module']:x for x in old if x['exit_code']==0}
receipts=[]
env=os.environ.copy()
env['PATH']='/home/agent/.elan/bin:'+env['PATH']
env['LAKE_ARTIFACT_CACHE']='false'
env['LEAN_PATH']=':'.join(map(str,[ROOT/'pnp-dec2/not-budget',HERE,out]))+':'+env.get('LEAN_PATH','')
failed=False
for item in plan['modules_in_build_order']:
    name=item['module']
    source=Path(item['path'])
    sha=hashlib.sha256(source.read_bytes()).hexdigest()
    item['sha256']=sha
    if name in by_name and by_name[name]['source_sha256']==sha and (out/(name+'.olean')).exists():
        receipts.append(by_name[name]);print(json.dumps({'module':name,'resumed_checked':True}),flush=True)
        continue
    cmd=['timeout','--kill-after=5s',str(a.timeout)+'s',str(ROOT/'pequalnp-proofs/tools/build.sh'),
         '--lake','env','lean','-j1','--root='+str(out),'-o',str(out/(name+'.olean')),str(source)]
    start=time.monotonic();before=resource.getrusage(resource.RUSAGE_CHILDREN)
    with (out/(name+'.log')).open('w') as log:
        r=subprocess.run(cmd,cwd=ROOT/'pequalnp-proofs/lean',env=env,stdout=log,stderr=subprocess.STDOUT)
    after=resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt=dict(module=name,source_sha256=sha,exit_code=r.returncode,
                 seconds=time.monotonic()-start,cpu_user=after.ru_utime-before.ru_utime,
                 cpu_system=after.ru_stime-before.ru_stime,
                 maxrss_kib_cumulative=after.ru_maxrss)
    receipts.append(receipt);receipt_path.write_text(json.dumps(receipts,indent=2)+'\n')
    item['status']='kernel_checked' if r.returncode==0 else 'compile_failed'
    manifest.write_text(json.dumps(plan,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)
    if r.returncode:
        print((out/(name+'.log')).read_text()[-5000:],flush=True)
        failed=True;break
plan['status']='compile_failed' if failed else 'all_modules_checked'
manifest.write_text(json.dumps(plan,indent=2)+'\n')
print(json.dumps({'finished':True,'exit_code':1 if failed else 0,
                  'checked_modules':sum(x['exit_code']==0 for x in receipts),
                  'wall_sum':sum(x['seconds'] for x in receipts)}),flush=True)
raise SystemExit(1 if failed else 0)

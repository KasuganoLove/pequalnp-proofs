from pathlib import Path
import os,subprocess,json,resource,time,hashlib
P=Path(__file__).resolve().parent;R=P.parent.parent
start=time.monotonic();results=[]
for mod in ['I3927PrecomputeA','I3927PrecomputeB']:
 r=subprocess.run(['python',str(P/'synth_compile.py'),str(P/(mod+'.lean')),'60'],cwd=P)
 receipt=json.load(open(P/(mod+'.build.json')));receipt['kind']='compile';results.append(receipt)
 if r.returncode:
  (P/'I3927Precompute-results.json').write_text(json.dumps(dict(status='compile_failed',results=results),indent=2)+'\n');raise SystemExit(r.returncode)
env=os.environ.copy();env['PATH']='/home/agent/.elan/bin:'+env['PATH'];env['LAKE_ARTIFACT_CACHE']='false';env['LEAN_PATH']=':'.join([str(R/'pnp-dec2/not-budget'),str(P)])+':'+env.get('LEAN_PATH','')
for mod in ['I3927PrecomputeA','I3927PrecomputeB']:
 if time.monotonic()-start>105:break
 cmd=['timeout','--kill-after=3s','45s',str(R/'pequalnp-proofs/tools/build.sh'),'--lake','env','lean','-j1','--run',str(P/'ReplayTiming.lean'),mod]
 before=resource.getrusage(resource.RUSAGE_CHILDREN);t=time.monotonic()
 log=P/(mod+'.replay.log')
 with log.open('w')as f:r=subprocess.run(cmd,cwd=R/'pequalnp-proofs/lean',env=env,stdout=f,stderr=subprocess.STDOUT)
 after=resource.getrusage(resource.RUSAGE_CHILDREN)
 d=dict(module=mod,kind='replay',exit_code=r.returncode,seconds=time.monotonic()-t,cpu_user=after.ru_utime-before.ru_utime,cpu_system=after.ru_stime-before.ru_stime,maxrss_kib_cumulative=after.ru_maxrss,source_sha256=hashlib.sha256((P/(mod+'.lean')).read_bytes()).hexdigest())
 (P/(mod+'.replay.json')).write_text(json.dumps(d,indent=2)+'\n');results.append(d);print(json.dumps(d),flush=True);print(log.read_text()[-2000:],flush=True)
 if r.returncode:break
report=dict(status='finished',elapsed_seconds=time.monotonic()-start,results=results)
(P/'I3927Precompute-results.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

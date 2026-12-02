from pathlib import Path
import os,subprocess,json,resource,time,hashlib,re
D=Path(__file__).resolve().parent;P=D.parent;W=P.parent.parent
start=time.monotonic();results=[]
for mod in ['I2047TenProbeA','I2047TenProbeB']:
 r=subprocess.run(['python',str(P/'synth_compile.py'),str(D/(mod+'.lean')),'25'])
 receipt=json.loads((D/(mod+'.build.json')).read_text());receipt['kind']='compile';results.append(receipt)
 if r.returncode:
  (D/'ten-lane-bench-results.json').write_text(json.dumps(dict(status='compile_failed',results=results),indent=2)+'\n');raise SystemExit(r.returncode)
env=os.environ.copy();env['PATH']='/home/agent/.elan/bin:'+env['PATH'];env['LAKE_ARTIFACT_CACHE']='false';env['LEAN_PATH']=':'.join([str(W/'pnp-dec2/not-budget'),str(P),str(D)])+':'+env.get('LEAN_PATH','')
for mod in ['I2047TenProbeA','I2047TenProbeB']:
 if mod.endswith('B') and time.monotonic()-start>43:break
 cmd=['timeout','--kill-after=3s','25s',str(W/'pequalnp-proofs/tools/build.sh'),'--lake','env','lean','-j1','--run',str(P/'ReplayTiming.lean'),mod]
 before=resource.getrusage(resource.RUSAGE_CHILDREN);t=time.monotonic();log=D/(mod+'.replay.log')
 with log.open('w')as f:r=subprocess.run(cmd,cwd=W/'pequalnp-proofs/lean',env=env,stdout=f,stderr=subprocess.STDOUT)
 after=resource.getrusage(resource.RUSAGE_CHILDREN);txt=log.read_text();timing=re.search(r'REPLAY .* milliseconds=(\d+)',txt)
 d=dict(module=mod,kind='replay',exit_code=r.returncode,seconds=time.monotonic()-t,cpu_user=after.ru_utime-before.ru_utime,cpu_system=after.ru_stime-before.ru_stime,maxrss_kib=after.ru_maxrss,pure_replay_seconds=int(timing[1])/1000 if timing else None,source_sha256=hashlib.sha256((D/(mod+'.lean')).read_bytes()).hexdigest())
 (D/(mod+'.replay.json')).write_text(json.dumps(d,indent=2)+'\n');results.append(d);print(json.dumps(d),flush=True);print(txt[-3000:],flush=True)
 if r.returncode:break
out=dict(status='finished',elapsed_seconds=time.monotonic()-start,results=results)
(D/'ten-lane-bench-results.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)

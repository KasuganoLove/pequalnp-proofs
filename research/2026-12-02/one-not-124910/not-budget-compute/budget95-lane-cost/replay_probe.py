from pathlib import Path
import os,subprocess,resource,time,json,hashlib,sys
P=Path(__file__).resolve().parent;D=P.parent;R=D.parent.parent;mod=sys.argv[1]
env=os.environ.copy();env['PATH']='/home/agent/.elan/bin:'+env['PATH'];env['LAKE_ARTIFACT_CACHE']='false';env['LEAN_PATH']=':'.join([str(R/'pnp-dec2/not-budget'),str(D),str(P)])+':'+env.get('LEAN_PATH','')
cmd=['timeout','--kill-after=3s','25s',str(R/'pequalnp-proofs/tools/build.sh'),'--lake','env','lean','-j1','--run',str(D/'ReplayTiming.lean'),mod]
before=resource.getrusage(resource.RUSAGE_CHILDREN);t=time.monotonic();log=P/(mod+'.replay.log')
with log.open('w')as f:r=subprocess.run(cmd,cwd=R/'pequalnp-proofs/lean',env=env,stdout=f,stderr=subprocess.STDOUT)
after=resource.getrusage(resource.RUSAGE_CHILDREN)
d=dict(module=mod,kind='replay',exit_code=r.returncode,seconds=time.monotonic()-t,cpu_user=after.ru_utime-before.ru_utime,cpu_system=after.ru_stime-before.ru_stime,maxrss_kib=after.ru_maxrss,source_sha256=hashlib.sha256((P/(mod+'.lean')).read_bytes()).hexdigest())
(P/(mod+'.replay.json')).write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d),flush=True);print(log.read_text()[-3000:],flush=True);raise SystemExit(r.returncode)

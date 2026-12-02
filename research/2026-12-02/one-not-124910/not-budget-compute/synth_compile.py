from pathlib import Path
import sys,subprocess,time,os,json,resource
P=Path(__file__).resolve().parent
R=P.parent.parent
source=Path(sys.argv[1]).resolve();timeout=int(sys.argv[2])if len(sys.argv)>2 else 90
name=source.stem;env=os.environ.copy();env['PATH']='/home/agent/.elan/bin:'+env['PATH'];env['LAKE_ARTIFACT_CACHE']='false'
env['LEAN_PATH']=':'.join([str(R/'pnp-dec2/not-budget'),str(P),str(source.parent)])+':'+env.get('LEAN_PATH','')
cmd=['timeout','--kill-after=5s',str(timeout)+'s',str(R/'pequalnp-proofs/tools/build.sh'),'--lake','env','lean','-j1','--root='+str(source.parent),'-o',str(source.with_suffix('.olean')),str(source)]
t=time.monotonic();b=resource.getrusage(resource.RUSAGE_CHILDREN)
with source.with_suffix('.log').open('w')as f:r=subprocess.run(cmd,cwd=R/'pequalnp-proofs/lean',env=env,stdout=f,stderr=subprocess.STDOUT)
a=resource.getrusage(resource.RUSAGE_CHILDREN)
d=dict(module=name,exit_code=r.returncode,seconds=time.monotonic()-t,cpu_user=a.ru_utime-b.ru_utime,cpu_system=a.ru_stime-b.ru_stime,maxrss_kib=a.ru_maxrss)
source.with_suffix('.build.json').write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d));print(source.with_suffix('.log').read_text()[-6000:]);raise SystemExit(r.returncode)

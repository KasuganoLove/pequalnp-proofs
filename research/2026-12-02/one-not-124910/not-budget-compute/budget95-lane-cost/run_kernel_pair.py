from pathlib import Path
import sys,subprocess,json,time,re
P=Path(__file__).resolve().parent;D=P.parent
start=time.monotonic();results=[];status='finished'
for mod in ['Budget95LaneA','Budget95LaneB']:
    r=subprocess.run([sys.executable,str(D/'synth_compile.py'),str(P/(mod+'.lean')),'25'])
    receipt=json.loads((P/(mod+'.build.json')).read_text());receipt['kind']='compile';results.append(receipt)
    if r.returncode:status='compile_failed';break
    r=subprocess.run([sys.executable,str(P/'replay_probe.py'),mod])
    receipt=json.loads((P/(mod+'.replay.json')).read_text())
    m=re.search(r'milliseconds=(\d+)',(P/(mod+'.replay.log')).read_text())
    receipt['pure_replay_seconds']=int(m[1])/1000 if m else None;results.append(receipt)
    if r.returncode:status='replay_failed';break
out={'status':status,'elapsed_seconds':time.monotonic()-start,'plan':str(P/'kernel-pair-plan.json'),'results':results}
(P/'kernel-pair-results.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2),flush=True)
raise SystemExit(0 if status=='finished' else 1)

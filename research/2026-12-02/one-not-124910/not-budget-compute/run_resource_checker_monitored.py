import json, os, pathlib, resource, signal, subprocess, time
W=pathlib.Path('/workspace/scratch/911358bbbac2');R=W/'pequalnp-proofs';D=W/'pnp-dec2/not-budget-compute'
label='ResourceProbe124910.after-move';out=D/(label+'.json');log=D/(label+'.log');stop=D/(label+'.stop')
assert not stop.exists(),'Remove only this probe stop request before a deliberate new run'
env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_')) and k!='ELAN_TOOLCHAIN'}
env['PATH']='/home/agent/.elan/bin:'+env.get('PATH','');env['LAKE_ARTIFACT_CACHE']='false'
args=['node',str(R/'tools/check-lean.mjs'),str(R/'lean/PEqualNP/Outside/ResourceProbe124910.lean'),str(D/'ResourceProbe124910.statement.txt'),'check']
HZ=os.sysconf('SC_CLK_TCK');records=[];started=time.monotonic();max_seen_rss=0;reason=None
before_vm=pathlib.Path('/proc/vmstat').read_text()
def read(p):
 try:return pathlib.Path(p).read_text()
 except OSError:return ''
def proc(pid):
 st=dict(x.split(':',1) for x in read(f'/proc/{pid}/status').splitlines() if ':' in x)
 if not st:return None
 ts=[]
 try: paths=list(pathlib.Path(f'/proc/{pid}/task').iterdir())
 except OSError:paths=[]
 for path in paths:
  s=read(path/'stat');a=s[s.rfind(')')+2:].split()
  if len(a)>20:ts.append({'tid':int(path.name),'state':a[0],'user_s':int(a[11])/HZ,'system_s':int(a[12])/HZ,'majflt':int(a[9]),'wchan':read(path/'wchan').strip()})
 io={x.split(':',1)[0]:int(x.split(':',1)[1]) for x in read(f'/proc/{pid}/io').splitlines() if ':' in x}
 return {'pid':pid,'ppid':int(st.get('PPid',0)),'command':read(f'/proc/{pid}/cmdline').replace(chr(0),' '),'rss_kib':int(st.get('VmRSS','0 kB').split()[0]),'threads':ts,'io':io}
def group():
 found=[]
 for q in pathlib.Path('/proc').iterdir():
  if q.name.isdigit():
   pid=int(q.name)
   try: same=os.getpgid(pid)==p.pid
   except (OSError,ProcessLookupError):same=False
   if same:
    x=proc(pid)
    if x:found.append(x)
 return found
with log.open('w') as f:
 p=subprocess.Popen(args,cwd=R,env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
 try:
  last=0
  while p.poll() is None:
   time.sleep(1);elapsed=time.monotonic()-started
   if stop.exists():reason='requested_own_probe_stop';break
   if elapsed>600:reason='600_second_own_probe_timeout';break
   if elapsed-last<15:continue
   last=elapsed;gs=group()
   max_seen_rss=max([max_seen_rss]+[x['rss_kib'] for x in gs])
   rec={'seconds':round(elapsed,3),'processes':gs,'meminfo':read('/proc/meminfo')};records.append(rec)
   summary={'seconds':round(elapsed,1),'processes':[{'pid':x['pid'],'exe':x['command'].split(' ')[0],'rss_gib':round(x['rss_kib']/1048576,3),'cpu_s':round(sum(t['user_s']+t['system_s'] for t in x['threads']),2),'read_gib':round(x['io'].get('read_bytes',0)/1073741824,3),'worker':[(t['state'],t['wchan']) for t in x['threads']]} for x in gs]}
   print(json.dumps(summary),flush=True)
   out.write_text(json.dumps({'purpose':'Official unmodified True resource probe; not the challenge theorem','command':args,'status':'running','records':records},indent=2))
 except KeyboardInterrupt:reason='interrupted_own_probe'
 finally:
  if p.poll() is None:
   try:os.killpg(p.pid,signal.SIGTERM)
   except ProcessLookupError:pass
   try:p.wait(timeout=5)
   except subprocess.TimeoutExpired:
    try:os.killpg(p.pid,signal.SIGKILL)
    except ProcessLookupError:pass
    p.wait()
  else:p.wait()
ru=resource.getrusage(resource.RUSAGE_CHILDREN)
result={'purpose':'Official unmodified True resource probe; not the challenge theorem','command':args,'seconds':time.monotonic()-started,'exit_code':p.returncode,'status':'finished' if reason is None else reason,'cpu_user':ru.ru_utime,'cpu_system':ru.ru_stime,'maxrss_kib':ru.ru_maxrss,'max_sampled_binary_rss_kib':max_seen_rss,'records':records,'vmstat_before':before_vm,'vmstat_after':read('/proc/vmstat')}
out.write_text(json.dumps(result,indent=2))
print(json.dumps({k:v for k,v in result.items() if k not in ['records','vmstat_before','vmstat_after']}),flush=True)
print('LOG_TAIL',log.read_text()[-8000:],flush=True)

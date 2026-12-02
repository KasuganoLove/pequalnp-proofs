from pathlib import Path
import json,os,itertools,subprocess,time
P=Path('.')
rootdata=json.load(open('synth-I2047-critical-root-profile.json'))
source=json.load(open('synth-I2047-dag-probes.json'))
inputs=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
M0=801045487;K0=11;TARGET=13341038215
known={x['M']:x for x in source['base']if x['M']&M0==x['M']}
for x in source['derived']:
 if x['M']&M0==x['M'] and (x['M']not in known or x['lower']>known[x['M']]['lower']):known[x['M']]=x
allm={r['M']for r in source['runs']if r['M']&M0==r['M']and r['M']!=M0}
allm|=set(known)
def av(s,m):return tuple(sorted({inputs[i]&m for i in range(12)if s>>i&1 and inputs[i]&m not in(0,m)}))
def flat(s,m):return sum(inputs[i]&m in(0,m)for i in range(12)if s>>i&1)
def scope(s,m):
 a=set(av(s,m))|{0,m}
 return sum(1<<i for i,x in enumerate(inputs)if x&m in a)
def hints(m,k):return[x for n,x in known.items()if n!=m and n&m==n and x['lower']<=k+1]
probes=[];certs=[];mapping=[];cache={};start=time.monotonic()
for root in sorted(rootdata['roots'],key=lambda r:-r['calls']):
 s=root['original_input_mask'];ms=set(allm)
 for n in (1,2,3):
  for rs in itertools.combinations([i for i in range(12)if s>>i&1],n):
   d=0
   for i in rs:d|=inputs[i]
   ms.add(M0&~d)
 choices=[]
 for m in ms:
  f=flat(s,m);k=K0-f
  if not m or not TARGET&m or TARGET&m==m or f==0 or k<0:continue
  ls=hints(m,k);lb=max((x['lower']for x in ls),default=1)
  I=scope(s,m);key=(m,k,av(I,m))
  choices.append(((k-lb,len(av(I,m)),m.bit_count(),k),m,k,I,ls,key))
 choices.sort(key=lambda x:x[0]);best=None;attempts=0
 for _,m,k,I,ls,key in choices:
  if time.monotonic()-start>150:break
  attempts+=1
  if key in cache:r=cache[key]
  else:
   env=dict(os.environ,BUDGET_ALLOWED_INPUTS=str(I))
   for e in ('BUDGET_ROOT','BUDGET_PROFILE','BUDGET_EXACT_FROM'):env.pop(e,None)
   cmd=['./budget_search_allowed_wide',str(m),str(k),'1','1','.15','0']+[f'{x["M"]}:{x["lower"]}'for x in ls]
   p=subprocess.run(cmd,capture_output=True,text=True,env=env)
   if p.returncode:raise RuntimeError(p.stderr)
   r=json.loads(p.stdout);r.update(M=m,available_input_mask=I,lanes=[{'M':x['M'],'lower':x['lower'],'id':x['id']}for x in ls],dependencies=[x['id']for x in ls],root_input_mask=s)
   probes.append(r);cache[key]=r
  if not r['found']and not r['timeout']:
   if best is None or r['calls']<best['calls']:best=r
   if r['calls']<100:break
  if attempts>=250:break
 if best:
  best=dict(best,id='six-projection-'+str(len(certs)));certs.append(best)
  mapping.append(dict(original_input_mask=s,root_index=root['root_index'],certificate_id=best['id'],M=best['M'],needed_K=K0-flat(s,best['M']),calls=best['calls']))
 else:mapping.append(dict(original_input_mask=s,root_index=root['root_index'],pending=True,attempts=attempts,direct_root_calls=root['calls']))
 output=dict(status='native_planning_only',M=M0,K=K0,budget=1,available_input_mask=2047,certificates=certs,mapping=mapping,probes=probes,seconds=time.monotonic()-start)
 Path('synth-critical-six-projections.json').write_text(json.dumps(output,indent=2)+'\n')
 print('ROOT',s,'best',None if best is None else {k:best[k]for k in ['M','K','calls','candidates']},'attempts',attempts,'elapsed',round(output['seconds'],2),flush=True)
print('DONE',len(certs),len(probes),round(time.monotonic()-start,2),flush=True)

from pathlib import Path
import json,subprocess,os
P=Path(__file__).resolve().parent
p=json.loads((P/'root4055-pruned-dag.json').read_text());main=p['main'];depth=3
assert(main['I'],main['M'],main['K'],main['budget'])==(2007,33814345695,12,1)
ls=[(x['M'],x['lower'])for x in main['lanes']]
assert len(ls)==19
cmd=[str(P/'env-budget-input-tree'),str(main['M']),str(main['K']),'1','1','5','0']+[f'{m}:{k}'for m,k in ls]
env=os.environ.copy()
for k in ('BUDGET_ROOT','BUDGET_PROFILE','BUDGET_EXACT_FROM'):env.pop(k,None)
env.update(BUDGET_ALLOWED_INPUTS='2007',BUDGET_TREE_FILE=str(P/'Root4055Main-tree.jsonl'),BUDGET_TREE_DEPTH=str(depth),BUDGET_PROFILE='1')
r=subprocess.run(cmd,capture_output=True,text=True,env=env,timeout=10,check=True)
d=json.loads(r.stdout)
assert not d['found']and not d['timeout']
for k,v in [('calls',15775),('candidates',402678),('roots',1),('roots_tested',1),('allowed_input_mask',2007)]:assert d[k]==v,(k,d[k],v)
(P/'Root4055Main-native-receipt.json').write_text(json.dumps(dict(d,command=cmd),indent=2)+'\n')
(P/'Root4055Main-native-profile.log').write_text(r.stderr)
nodes={}
for line in (P/'Root4055Main-tree.jsonl').read_text().splitlines():
 n=json.loads(line);key=tuple(n['path']);assert key not in nodes;nodes[key]=n
for key,n in nodes.items():
 if len(key)==1:n['root_index']=key[0]
 else:n['child_index']=key[-1]
 if len(key)<=depth:
  n['children']=[v for k,v in sorted(nodes.items())if k[:-1]==key]
  assert n['calls']==1+sum(c['calls']for c in n['children']),(key,n['calls'])
roots=[nodes[(i,)]for i in range(d['roots'])]
profile=dict(M=main['M'],target=main['target'],K=main['K'],budget=1,available_input_mask=2007,lanes=ls,roots=roots,native_receipt=d,scope='all rootsNI; fixed original input mask 2007; native planning only')
(P/'Root4055Main-tree-profile.json').write_text(json.dumps(profile,indent=2)+'\n')
print(json.dumps(dict(calibrated=True,root_count=d['roots'],calls=d['calls'],candidates=d['candidates'],dump_nodes=len(nodes),depth=depth)))

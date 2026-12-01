import argparse, json, pathlib, sys, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'circuits'))
import z3
from cnf_synth import CNF

p=argparse.ArgumentParser();p.add_argument('mode',choices=['cnf','bv']);p.add_argument('--seed',type=int,default=0);p.add_argument('--timeout-ms',type=int,default=60000);p.add_argument('--output',required=True);args=p.parse_args()
audit=json.loads((pathlib.Path(__file__).resolve().parent/'clb167-audit.json').read_text())
fixed=audit['standalone_negative9']['gates'];target=audit['mask'];width=16;k=6
base=[sum(1<<(4*i+j) for j in range(4))for i in range(4)]
base += [sum(1<<(4*i+j)for i in range(4))for j in range(4)]
for op,(a,b) in fixed:base.append(base[a]|base[b]if op=='or'else base[a]&base[b])
assert len(base)==17 and base[16]==audit['complement_mask']
selectors=[]
if args.mode=='bv':
    slv=z3.SolverFor('QF_BV');slv.set(timeout=args.timeout_ms,random_seed=args.seed)
    values=[z3.BitVecVal(v,width)for v in base]
    def mux(index,vs):
        v=vs[-1]
        for j in range(len(vs)-2,-1,-1):v=z3.If(index==j,vs[j],v)
        return v
    for j in range(k):
        a,b=z3.BitVecs(f'a{j} b{j}',5);o=z3.Bool(f'or{j}');v=z3.BitVec(f'v{j}',width)
        slv.add(z3.ULE(a,b),z3.ULT(b,len(values)))
        av,bv=mux(a,values),mux(b,values)
        slv.add(v==z3.If(o,av|bv,av&bv))
        selectors.append((a,b,o));values.append(v)
    slv.add(values[-1]==target)
    def extract(model):
        return [['or'if z3.is_true(model.eval(o))else'and',[model.eval(a).as_long(),model.eval(b).as_long()]]for a,b,o in selectors]
else:
    q=CNF();vs=[[1 if (v>>t)&1 else -1 for t in range(width)]for v in base]
    for j in range(k):
        h=len(vs);a=[q.var()for _ in range(h)];b=[q.var()for _ in range(h)];o=q.var()
        av=[q.var()for _ in range(width)];bv=[q.var()for _ in range(width)];v=[q.var()for _ in range(width)]
        q.one(a);q.one(b)
        for i in range(h):
            for t in range(width):q.equ(a[i],av[t],vs[i][t]);q.equ(b[i],bv[t],vs[i][t])
        for t in range(width):
            q.clause(o,-v[t],av[t]);q.clause(o,-v[t],bv[t]);q.clause(o,v[t],-av[t],-bv[t])
            q.clause(-o,v[t],-av[t]);q.clause(-o,v[t],-bv[t]);q.clause(-o,-v[t],av[t],bv[t])
        for i in range(h):
            for z in range(i):q.clause(-a[i],-b[z])
        selectors.append((a,b,o));vs.append(v)
    for t in range(width):q.clause(vs[-1][t]if(target>>t)&1 else-vs[-1][t])
    atoms=[None]+[z3.Bool(f'p{i}')for i in range(1,q.n+1)]
    slv=z3.Tactic('sat').solver();slv.set(timeout=args.timeout_ms,random_seed=args.seed)
    slv.add(*[z3.Or([atoms[abs(i)]if i>0 else z3.Not(atoms[-i])for i in clause])for clause in q.cs])
    def extract(model):
        pick=lambda ls:next(i for i,v in enumerate(ls)if z3.is_true(model.eval(atoms[v])))
        return [['or'if z3.is_true(model.eval(atoms[o]))else'and',[pick(a),pick(b)]]for a,b,o in selectors]
started=time.monotonic();r=slv.check();result={'scope':'Fixed nine-gate negative cone, at most six additional AO gates; repeated operands allowed to pad shorter witnesses.','mode':args.mode,'seed':args.seed,'status':str(r),'seconds':time.monotonic()-started}
if r==z3.sat:
    added=extract(slv.model());gates=fixed+added;output=22;negative_output=16
    for i in range(4):
        for j in range(4):
            wires=[x==i for x in range(4)]+[y==j for y in range(4)]
            for op,(a,b)in gates:wires.append(wires[a]or wires[b]if op=='or'else wires[a]and wires[b])
            assert wires[output]==bool((target>>(4*i+j))&1)
            assert wires[negative_output]==(not bool((target>>(4*i+j))&1))
    result['witness']={'gates':gates,'output':output,'complement_output':negative_output}
    result['scalar_checked_pairs']=16
else:result['reason']=slv.reason_unknown()
pathlib.Path(args.output).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2),flush=True)

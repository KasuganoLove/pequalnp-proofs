import pathlib, argparse, json, time
import z3

class CNF:
    def __init__(self):
        self.n=1;self.cs=[[1]]
    def var(self):
        self.n+=1;return self.n
    def clause(self,*ls):
        ls=set(ls)
        if 1 in ls or any(-l in ls for l in ls):return
        ls.discard(-1);self.cs.append(list(ls))
    def one(self,ls):
        self.clause(*ls)
        for i,a in enumerate(ls):
            for b in ls[:i]:self.clause(-a,-b)
    def equ(self,guard,a,b):
        self.clause(-guard,-a,b);self.clause(-guard,a,-b)

def synth(n,m,target,k,timeout,not_count,seed,banned=()):
    q=CNF();w=n*m;ni=n+m
    base=[sum(1<<(m*i+j) for j in range(m))for i in range(n)]
    base += [sum(1<<(m*i+j)for i in range(n))for j in range(m)]
    vs=[[1 if (p>>t)&1 else -1 for t in range(w)]for p in base]
    selectors=[]
    for j in range(k):
        h=ni+j;a=[q.var()for _ in range(h)];b=[q.var()for _ in range(h)];o=[q.var()for _ in range(3)]
        av=[q.var()for _ in range(w)];bv=[q.var()for _ in range(w)];v=[q.var()for _ in range(w)]
        q.one(a);q.one(b);q.one(o)
        for i in banned:q.clause(-a[i]);q.clause(-b[i])
        for i in range(h):
            for t in range(w):q.equ(a[i],av[t],vs[i][t]);q.equ(b[i],bv[t],vs[i][t])
        for t in range(w):
            # AND
            q.clause(-o[0],-v[t],av[t]);q.clause(-o[0],-v[t],bv[t]);q.clause(-o[0],v[t],-av[t],-bv[t])
            # OR
            q.clause(-o[1],v[t],-av[t]);q.clause(-o[1],v[t],-bv[t]);q.clause(-o[1],-v[t],av[t],bv[t])
            # NOT
            q.clause(-o[2],-v[t],-av[t]);q.clause(-o[2],v[t],av[t])
        for i in range(h):
            for z in range(i):q.clause(-a[i],-b[z])
            q.clause(-a[i],-b[i],o[2])
            q.clause(-o[2],-a[i],b[i])
        if selectors:
            pa,pb,po=selectors[-1]
            for p in range(len(pb)):
                for z in range(p):q.clause(-pb[p],-b[z])
        # A minimal nonconstant circuit has no redundant truth value.
        for prev in vs:
            diff=[]
            for x,y in zip(v,prev):
                d=q.var();diff.append(d)
                q.clause(-d,x,y);q.clause(-d,-x,-y);q.clause(d,-x,y);q.clause(d,x,-y)
            q.clause(*diff)
        q.clause(*v);q.clause(*[-x for x in v])
        vs.append(v);selectors.append((a,b,o))
    for t in range(w):q.clause(vs[-1][t] if (target>>t)&1 else -vs[-1][t])
    for j in range(k-1):q.clause(*[s[ni+j]for a,b,o in selectors[j+1:]for s in [a,b]])
    atoms=[None]+[z3.Bool(f'p{i}')for i in range(1,q.n+1)]
    slv=z3.Tactic('sat').solver();slv.set(timeout=timeout,random_seed=seed)
    slv.add(*[z3.Or([atoms[abs(i)] if i>0 else z3.Not(atoms[-i])for i in clause])for clause in q.cs])
    if not_count is not None:slv.add(z3.PbEq([(atoms[o[2]],1)for a,b,o in selectors],not_count))
    print('encoding',q.n,'vars',len(q.cs),'clauses',flush=True)
    start=time.time();r=slv.check()
    out=dict(n=n,m=m,target=target,gates=k,status=str(r),elapsed=time.time()-start,seed=seed,not_count=not_count)
    if r==z3.sat:
        model=slv.model();pick=lambda ls:next(i for i,v in enumerate(ls) if z3.is_true(model.eval(atoms[v])))
        gs=[];vals=list(base);mask=(1<<w)-1
        for a,b,o in selectors:
            ia,ib,op=pick(a),pick(b),pick(o);gs.append([['and','or','not'][op],[ia]if op==2 else[ia,ib]])
            vals.append(vals[ia]&vals[ib]if op==0 else vals[ia]|vals[ib]if op==1 else mask^vals[ia])
        assert vals[-1]==target
        out['witness']=dict(gates=gs,output=ni+k-1)
    else:out['reason']=slv.reason_unknown()
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('m',type=int);p.add_argument('target',type=int);p.add_argument('gates',type=int);p.add_argument('--timeout-ms',type=int,default=180000);p.add_argument('--not-count',type=int);p.add_argument('--seed',type=int,default=1);p.add_argument('--ban',nargs='*',type=int,default=[]);p.add_argument('--output')
    a=p.parse_args();out=synth(a.n,a.m,a.target,a.gates,a.timeout_ms,a.not_count,a.seed,a.ban);t=json.dumps(out,indent=2);print(t,flush=True)
    if a.output:pathlib.Path(a.output).write_text(t+'\n')

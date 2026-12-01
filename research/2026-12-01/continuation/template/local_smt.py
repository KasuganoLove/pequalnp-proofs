import argparse
import json
from pathlib import Path
import sys
import time
import z3

OPS = ['E', 'eq', 'lt', 'and', 'or', 'not', 'ex', 'prev']
BASE = [('E',1,2), ('prev',7,0), ('lt',2,1), ('and',2,1), ('not',4,0),
        ('and',5,3), ('ex',2,6), ('ex',1,7), ('or',5,8), ('or',9,3)]

def mask(n, pred):
    return sum(1 << (x+n*y) for y in range(n) for x in range(n) if pred(x,y))

def edge(m,x,y):
    lo,hi=sorted((x,y))
    return x!=y and bool((m >> (hi*(hi-1)//2+lo))&1)

def quantify(n,v,a):
    if a==1:
        return mask(n, lambda x,y:any(v&(1<<(i+n*y)) for i in range(n)))
    return mask(n, lambda x,y:any(v&(1<<(x+n*i)) for i in range(n)))

def evaluate(rules,n,m):
    state=[0]*len(rules)
    full=(1<<(n*n))-1
    for _ in range(len(rules)*n*n):
        cur=[]
        for op,a,b in rules:
            if op in ('E','eq','lt'):
                def f(x,y):
                    u=x if a==1 else y;v=x if b==1 else y
                    return edge(m,u,v) if op=='E' else (u==v if op=='eq' else u<v)
                v=mask(n,f)
            elif op=='and':v=cur[a-1]&cur[b-1]
            elif op=='or':v=cur[a-1]|cur[b-1]
            elif op=='not':v=full^cur[a-1]
            elif op=='prev':v=state[a-1]
            else:v=quantify(n,cur[b-1],a)
            cur.append(v)
        state=cur
    return state[-1]==full

def failures(rules):
    return [(n,m) for n in range(1,5) for m in range(1<<(n*(n-1)//2))
            if evaluate(rules,n,m)!=(n<4 or m!=63)]


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--changes',type=int,default=3)
    p.add_argument('--timeout-ms',type=int,default=180000)
    p.add_argument('--output',required=True)
    args=p.parse_args()
    s=z3.SolverFor('QF_BV');s.set(timeout=args.timeout_ms,random_seed=5)
    params=[];changes=[]
    for j,(name,aa,bb) in enumerate(BASE):
        op=z3.BitVec('op'+str(j),3);a=z3.BitVec('a'+str(j),4);b=z3.BitVec('b'+str(j),4)
        atom=z3.And(z3.ULE(op,2),z3.UGE(a,1),z3.ULE(a,2),z3.UGE(b,1),z3.ULE(b,2))
        binary=z3.And(z3.Or(op==3,op==4),z3.UGE(a,1),z3.ULE(a,j),z3.UGE(b,1),z3.ULE(b,j))
        neg=z3.And(op==5,z3.UGE(a,1),z3.ULE(a,j),b==0)
        ex=z3.And(op==6,z3.UGE(a,1),z3.ULE(a,2),z3.UGE(b,1),z3.ULE(b,j))
        prev=z3.And(op==7,z3.UGE(a,1),z3.ULE(a,10),b==0)
        s.add(z3.Or(atom,binary,neg,ex,prev))
        params.append((op,a,b));changes.append(z3.Not(z3.And(op==OPS.index(name),a==aa,b==bb)))
    s.add(z3.PbLe([(c,1) for c in changes],args.changes))

    def get(vals,idx,width):
        out=z3.BitVecVal(0,width)
        for i,v in enumerate(vals,1):out=z3.If(idx==i,v,out)
        return out

    def ex_expr(v,n,a):
        # Each variable of the two-variable relation is a base-n tuple digit.
        out=[]
        for t in range(n*n):
            x,y=t%n,t//n
            inds=[i+n*y for i in range(n)] if a==1 else [x+n*i for i in range(n)]
            q=z3.Extract(inds[0],inds[0],v)
            for idx in inds[1:]:q=q|z3.Extract(idx,idx,v)
            out.append(q)
        return z3.Concat(*reversed(out)) if len(out)>1 else out[0]

    examples=[]
    def add_example(n,m):
        if (n,m) in examples:return
        examples.append((n,m));w=n*n;full=(1<<w)-1
        atom_vals={}
        for op in range(3):
            for a in (1,2):
                for b in (1,2):
                    def pred(x,y):
                        u=x if a==1 else y;v=x if b==1 else y
                        return edge(m,u,v) if op==0 else (u==v if op==1 else u<v)
                    atom_vals[op,a,b]=mask(n,pred)
        state=[z3.BitVecVal(0,w)]*10
        for t in range(10*n*n):
            cur=[]
            for j,(op,a,b) in enumerate(params):
                av,bv=get(cur,a,w),get(cur,b,w)
                atom=z3.BitVecVal(0,w)
                for (oo,aa,bb),value in atom_vals.items():
                    atom=z3.If(z3.And(op==oo,a==aa,b==bb),z3.BitVecVal(value,w),atom)
                ex=z3.If(a==1,ex_expr(bv,n,1),ex_expr(bv,n,2))
                expr=z3.If(z3.ULE(op,2),atom,z3.If(op==3,av&bv,z3.If(op==4,av|bv,z3.If(op==5,~av,z3.If(op==6,ex,get(state,a,w))))))
                out=z3.BitVec(f'v_{n}_{m}_{t}_{j}',w)
                s.add(out==expr);cur.append(out)
            state=cur
        s.add((state[-1]==full)==(n<4 or m!=63))
        print('added',n,m,'assertions',len(s.assertions()),flush=True)

    for n in range(1,5):add_example(n,(1<<(n*(n-1)//2))-1)
    start=time.time()
    for attempt in range(25):
        r=s.check();print('attempt',attempt,'status',r,'elapsed',time.time()-start,flush=True)
        if r!=z3.sat:
            Path(args.output).write_text(json.dumps({'status':str(r),'reason':s.reason_unknown(),'examples':examples,'seconds':time.time()-start},indent=2));return
        model=s.model();rules=[(OPS[model.eval(op).as_long()],model.eval(a).as_long(),model.eval(b).as_long()) for op,a,b in params]
        bad=failures(rules);print('candidate',rules,'failures',bad,flush=True)
        if not bad:
            Path(args.output).write_text(json.dumps({'status':'sat','rules':rules,'examples':examples,'seconds':time.time()-start},indent=2));return
        for n,m in bad[:3]:add_example(n,m)
    Path(args.output).write_text(json.dumps({'status':'budget','examples':examples},indent=2))

if __name__=='__main__':main()

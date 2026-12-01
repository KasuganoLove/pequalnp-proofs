import argparse
import json
import pathlib
import time

import z3


def synth(n, m, target, k, allow_not=False, timeout_ms=180000, seed=0):
    width = n * m
    iw = (n + m + k).bit_length()
    base = [sum(1 << (m * i + j) for j in range(m)) for i in range(n)]
    base += [sum(1 << (m * i + j) for i in range(n)) for j in range(m)]
    s = z3.SolverFor('QF_BV')
    s.set(timeout=timeout_ms, random_seed=seed)
    wires = [z3.BitVecVal(x, width) for x in base]
    sels = []
    def mux(idx, ws):
        val = ws[-1]
        for t in range(len(ws) - 2, -1, -1):
            val = z3.If(idx == t, ws[t], val)
        return val
    for j in range(k):
        a = z3.BitVec(f'a{j}', iw)
        b = z3.BitVec(f'b{j}', iw)
        o = z3.BitVec(f'o{j}', 2)
        v = z3.BitVec(f'v{j}', width)
        s.add(z3.ULT(a, len(wires)), z3.ULT(b, len(wires)))
        if allow_not:
            s.add(z3.ULE(o, 2), z3.If(o == 2, a == b, z3.ULT(a, b)))
        else:
            s.add(z3.ULE(o, 1), z3.ULT(a, b))
        if sels:
            pa, pb, po = sels[-1]
            s.add(z3.ULE(pb, b))
            s.add(z3.Implies(pb == b, z3.ULE(pa, a)))
            s.add(z3.Implies(z3.And(pb == b, pa == a), z3.ULT(po, o)))
        av, bv = mux(a, wires), mux(b, wires)
        s.add(v == z3.If(o == 0, av & bv, z3.If(o == 1, av | bv, ~av)))
        s.add(z3.And([v != p for p in wires]))
        s.add(v != 0, v != (1 << width) - 1)
        sels.append((a, b, o))
        wires.append(v)
    s.add(wires[-1] == target)
    # Every non-final gate participates in the output cone.
    for j in range(k-1):
        wid = n + m + j
        s.add(z3.Or([z3.Or(a == wid, b == wid) for a,b,o in sels[j+1:]]))
    start = time.time()
    result = s.check()
    out = dict(n=n,m=m,target=target,gates=k,status=str(result),elapsed=time.time()-start,seed=seed)
    if result == z3.sat:
        model=s.model()
        ops=['and','or','not']
        gs=[]
        vals=list(base)
        mask=(1<<width)-1
        for a,b,o in sels:
            ia=model.eval(a).as_long();ib=model.eval(b).as_long();op=model.eval(o).as_long()
            ins=[ia] if op==2 else [ia,ib]
            gs.append([ops[op],ins])
            vals.append(vals[ia]&vals[ib] if op==0 else vals[ia]|vals[ib] if op==1 else mask^vals[ia])
        assert vals[-1]==target
        out['witness']=dict(gates=gs,output=n+m+k-1)
    else:
        out['reason']=s.reason_unknown()
    return out


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('n',type=int);ap.add_argument('m',type=int)
    ap.add_argument('target',type=int);ap.add_argument('gates',type=int)
    ap.add_argument('--not',action='store_true',dest='allow_not')
    ap.add_argument('--timeout-ms',type=int,default=180000)
    ap.add_argument('--seed',type=int,default=0)
    ap.add_argument('--output')
    a=ap.parse_args()
    r=synth(a.n,a.m,a.target,a.gates,a.allow_not,a.timeout_ms,a.seed)
    txt=json.dumps(r,indent=2)
    print(txt,flush=True)
    if a.output:pathlib.Path(a.output).write_text(txt+'\n')

import argparse
import json
from pathlib import Path
import sys
import time

import z3


def solve(mask, k, timeout, seed=0):
    n = 4
    width = n * n
    all_bits = (1 << width) - 1
    base = [sum(1 << (n * i + j) for j in range(n)) for i in range(n)]
    base += [sum(1 << (n * i + j) for i in range(n)) for j in range(n)]
    iw = (8 + k).bit_length()
    solver = z3.SolverFor('QF_BV')
    solver.set(timeout=timeout, random_seed=seed)
    wires = [z3.BitVecVal(v, width) for v in base]
    selectors = []

    def mux(idx, vals):
        value = vals[-1]
        for i in range(len(vals) - 2, -1, -1):
            value = z3.If(idx == i, vals[i], value)
        return value

    for j in range(k):
        a, b = z3.BitVecs(f'a{j} b{j}', iw)
        is_or = z3.Bool(f'or{j}')
        value = z3.BitVec(f'v{j}', width)
        solver.add(z3.ULT(a, b), z3.ULT(b, len(wires)))
        av, bv = mux(a, wires), mux(b, wires)
        solver.add(value == z3.If(is_or, av | bv, av & bv))
        solver.add(z3.And([value != v for v in wires]))
        solver.add(value != 0, value != all_bits)
        if selectors:
            pa, pb, po = selectors[-1]
            solver.add(z3.ULE(pb, b))
            solver.add(z3.Implies(pb == b, z3.ULE(pa, a)))
            solver.add(z3.Implies(z3.And(pb == b, pa == a), z3.And(z3.Not(po), is_or)))
        selectors.append((a, b, is_or))
        wires.append(value)

    targets = (mask, all_bits ^ mask)
    solver.add(z3.Or([wires[-1] == v for v in targets]))
    solver.add(z3.Or([v == targets[0] for v in wires[8:]]))
    solver.add(z3.Or([v == targets[1] for v in wires[8:]]))
    for j in range(k - 1):
        wi = 8 + j
        solver.add(z3.Or(wires[wi] == targets[0], wires[wi] == targets[1],
            *[z3.Or(a == wi, b == wi) for a, b, _ in selectors[j+1:]]))

    start = time.time()
    result = solver.check()
    report = {'mask': mask, 'gate_bound': k, 'seed': seed, 'status': str(result), 'seconds': time.time()-start}
    if result == z3.sat:
        m = solver.model()
        vals, gates = list(base), []
        for a, b, op in selectors:
            ai, bi = m.eval(a).as_long(), m.eval(b).as_long()
            is_or = z3.is_true(m.eval(op))
            gates.append(['or' if is_or else 'and', [ai, bi]])
            vals.append(vals[ai] | vals[bi] if is_or else vals[ai] & vals[bi])
        assert targets[0] in vals and targets[1] in vals
        report['witness'] = {'gates': gates, 'output': vals.index(targets[0]), 'complement_output': vals.index(targets[1])}
    elif result == z3.unknown:
        report['reason'] = solver.reason_unknown()
    return report


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('mask', type=int)
    p.add_argument('gates', type=int)
    p.add_argument('--timeout-ms', type=int, default=120000)
    p.add_argument('--seed', type=int, default=0)
    p.add_argument('--output', required=True)
    a = p.parse_args()
    r = solve(a.mask, a.gates, a.timeout_ms, a.seed)
    text = json.dumps(r, indent=2)
    Path(a.output).write_text(text+'\n')
    print(text, flush=True)

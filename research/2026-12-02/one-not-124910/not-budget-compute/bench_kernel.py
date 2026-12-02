"""Time a genuine Lean kernel refutation of one selected live-input root.

Generated literals are research benchmarks only.  The official submission must
reconstruct them under the challenge's source restrictions.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REPO = ROOT / 'pequalnp-proofs'

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mask', type=int, default=4030)
    ap.add_argument('--timeout', type=int, default=180)
    ap.add_argument('--module', default='BudgetCompute')
    ap.add_argument('--function', default='PEqualNP.Research.NotBudgetCompute.noptN')
    ap.add_argument('--suffix', default='')
    ap.add_argument('--lanes', type=Path)
    ap.add_argument('--skip-check', action='store_true')
    ap.add_argument('--child', type=int)
    args = ap.parse_args()
    nodes = json.loads((HERE / 'nodes.json').read_text())[:-1]
    lanes = [(n['M'], n['K'] + 1) for n in nodes]
    if args.lanes:
        data = json.loads(args.lanes.read_text())
        if isinstance(data, dict):
            data = data['lanes']
        lanes = [(n['M'], n.get('lower', n.get('K', 0) + 1)) if isinstance(n, dict)
                 else (n[0], n[1]) for n in data]
    child = None
    if args.child is not None:
        child_data = json.loads((HERE / 'root2007-children.json').read_text())
        lanes = [tuple(p) for p in child_data['lanes']]
        child = child_data['children'][args.child]
        assert child['child_index'] == args.child
    M, target, K = (1 << 36) - 1, 13341038215, 13
    pairs = [(p, q) for p in range(36) if target >> p & 1
             for q in range(36) if (M ^ target) >> q & 1]
    m60 = (1 << len(pairs)) - 1
    guard = sum(32 << (6 * i) for i in range(len(lanes)))
    binit = sum((32 + K - lb) << (6 * i) for i, (_, lb) in enumerate(lanes))
    inputs = [63,4032,258048,16515072,1056964608,67645734912,
              1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
    wires = []
    for idx, tt in enumerate(inputs):
        if not (args.mask >> idx & 1):
            continue
        lo = sum(((tt >> p) & 1) << i for i, (p, _) in enumerate(pairs))
        hi = sum(((tt >> q) & 1) << i for i, (_, q) in enumerate(pairs))
        s1 = lo ^ hi
        s0 = lo & s1
        a = sum((int(tt & m == 0)) << (6*i) for i, (m, _) in enumerate(lanes))
        b = sum((int(tt & m == m)) << (6*i) for i, (m, _) in enumerate(lanes))
        wires.append((tt, lo, hi, s0, s1, a, b, a | b))
    pz = binit - sum(w[7] for w in wires)
    k_eval, budget_eval, ls_eval = K, 1, 0
    if child is not None:
        fields = ['tt', 'lo', 'hi', 's0', 's1', 'a', 'b', 'c']
        wires = [tuple(w[f] for f in fields) for w in child['wires']]
        pz, k_eval, budget_eval, ls_eval = (child[k] for k in ['pz','k','budget','ls'])
    assert pz & guard == guard
    lit = '[\n' + ',\n'.join('  ⟨' + ', '.join(map(str, w)) + '⟩' for w in wires) + '\n]'
    name = (f'KernelChild{args.child}' if child is not None else f'KernelRoot{args.mask}') + args.suffix
    source = HERE / f'{name}.lean'
    claim = f'''theorem refuted : {args.function} true {M} {target} {M ^ target}
    {m60} {guard} {k_eval} {budget_eval} {ls_eval} {pz} wires = false := by
  decide +kernel'''
    if args.skip_check:
        claim = 'theorem imported_only : True := True.intro'
    source.write_text(f'''import {args.module}
open PEqualNP.Outside.V_meta_125422__k13_aux
namespace PEqualNP.Research.{name}
def wires : List W := {lit}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
{claim}
end PEqualNP.Research.{name}
''')
    cmd = [str(REPO / 'tools/build.sh'), '--lake', 'env', 'bash', '-c',
           'export LEAN_PATH="$PNP_BENCH_MODULES:$LEAN_PATH"; exec lean -j1 --root="$PNP_BENCH_MODULES" "$PNP_BENCH_SOURCE"']
    env = os.environ.copy()
    env['PATH'] = '/home/agent/.elan/bin:' + env['PATH']
    env['LAKE_ARTIFACT_CACHE'] = 'false'
    env['PNP_BENCH_MODULES'] = str(HERE)
    env['PNP_BENCH_SOURCE'] = str(source)
    started = time.monotonic()
    usage0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    timed = False
    with (HERE / f'{name}.log').open('w') as log:
        p = subprocess.Popen(cmd, cwd=REPO / 'lean', env=env, stdout=log,
                             stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = p.wait(timeout=args.timeout)
        except subprocess.TimeoutExpired:
            import signal
            timed = True
            os.killpg(p.pid, signal.SIGTERM)
            code = p.wait(timeout=10)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt = dict(input_mask=args.mask, lanes=len(lanes), live_wires=len(wires),
                   child_index=args.child, k=k_eval, budget=budget_eval,
                   native_calls=None if child is None else child['calls'],
                   native_candidates=None if child is None else child['candidates'],
                   module=args.module, function=args.function, timeout=timed,
                   seconds=time.monotonic()-started, exit_code=code,
                   user_seconds=usage.ru_utime-usage0.ru_utime,
                   system_seconds=usage.ru_stime-usage0.ru_stime,
                   peak_rss_kb=usage.ru_maxrss, import_only=args.skip_check,
                   sha256=hashlib.sha256(source.read_bytes()).hexdigest())
    (HERE / f'{name}.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt), flush=True)
    print((HERE / f'{name}.log').read_text()[-5000:])

if __name__ == '__main__':
    main()

"""Time a genuine Lean kernel refutation.

Defaults preserve the literal root-4030 benchmark. --input-mask restricts the
available original inputs; --mode root/roots/node evaluates actual rootsNI or
runNodeNI. --actual-child uses a slice of the actual kidsN list. --emit-only
never starts Lean. Native literal states alone do not prove root coverage.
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
    ap.add_argument('--mask', type=int, default=None)
    ap.add_argument('--input-mask', type=int, help='Available original input indices; default all 12')
    ap.add_argument('--cell', type=int, default=(1 << 36)-1)
    ap.add_argument('--k', type=int, default=13)
    ap.add_argument('--budget', type=int, default=1)
    ap.add_argument('--mode', choices=['literal','root','roots','node'], default='literal')
    ap.add_argument('--emit-only', action='store_true')
    ap.add_argument('--child-profile', type=Path)
    ap.add_argument('--actual-child', action='store_true')
    ap.add_argument('--root-index', type=int, help='Optional zero-based actual rootsNI index')
    ap.add_argument('--timeout', type=int, default=180)
    ap.add_argument('--module', default='BudgetCompute')
    ap.add_argument('--function', default='PEqualNP.Research.NotBudgetCompute.noptN')
    ap.add_argument('--suffix', default='')
    ap.add_argument('--lanes', type=Path)
    ap.add_argument('--skip-check', action='store_true')
    ap.add_argument('--child', type=int)
    args = ap.parse_args()
    if args.mask is None:
        args.mask = args.input_mask if args.input_mask is not None else 4030
    if args.input_mask is not None and (not 0 <= args.input_mask < 4096 or args.mask & ~args.input_mask):
        ap.error('selected --mask must be a subset of the 12-bit --input-mask')
    if args.actual_child and args.child is None:
        ap.error('--actual-child requires --child')
    if args.child is not None and args.mode != 'literal':
        ap.error('--child cannot be combined with --mode')
    nodes = json.loads((HERE / 'nodes.json').read_text())[:-1]
    lanes = [(n['M'], n['K'] + 1) for n in nodes if n['M'] & args.cell == n['M']]
    if args.lanes:
        data = json.loads(args.lanes.read_text())
        if isinstance(data, dict):
            data = data.get('lanes', data.get('selected'))
        lanes = [(n['M'], n.get('lower', n.get('K', 0) + 1)) if isinstance(n, dict)
                 else (n[0], n[1]) for n in data]
    child = None
    if args.child is not None:
        child_data = json.loads((args.child_profile or HERE / 'root2007-children.json').read_text())
        lanes = [tuple(p) for p in child_data['lanes']]
        args.cell = child_data.get('M', args.cell)
        args.k = child_data.get('K', args.k)
        args.budget = child_data.get('budget', args.budget)
        args.mask = child_data.get('input_mask', args.mask)
        if args.input_mask is None:
            args.input_mask = child_data.get('available_input_mask', child_data.get('allowed_input_mask'))
        child = child_data['children'][args.child]
        assert child['child_index'] == args.child
    M, target, K = args.cell, 13341038215 & args.cell, args.k
    if args.input_mask is not None and (not 0 <= args.input_mask < 4096 or
            (args.root_index is None and args.mask & ~args.input_mask)):
        ap.error('profile/live mask conflicts with available inputs; use --root-index for projected native indices')
    if not 0 <= M < (1 << 36) or not 0 <= K <= 30 or args.budget < 0:
        ap.error('invalid cell, gate count, or budget')
    if any(m & M != m or not 1 <= lb <= 31 for m,lb in lanes):
        ap.error('lane masks/bounds incompatible with selected cell')
    pairs = [(p, q) for p in range(36) if target >> p & 1
             for q in range(36) if (M ^ target) >> q & 1]
    m60 = (1 << len(pairs)) - 1
    guard = sum(32 << (6 * i) for i in range(len(lanes)))
    binit = sum((32 + K - lb) << (6 * i) for i, (_, lb) in enumerate(lanes))
    inputs = [63,4032,258048,16515072,1056964608,67645734912,
              1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
    available_mask = args.input_mask if args.input_mask is not None else 4095
    actual_I = [tt for idx,tt in enumerate(inputs) if available_mask >> idx & 1]
    wires = []
    seen = set()
    for idx, tt in enumerate(inputs):
        if not (args.mask >> idx & 1):
            continue
        tt &= M
        if tt in (0, M) or tt in seen:
            continue
        seen.add(tt)
        lo = sum(((tt >> p) & 1) << i for i, (p, _) in enumerate(pairs))
        hi = sum(((tt >> q) & 1) << i for i, (_, q) in enumerate(pairs))
        s1 = lo ^ hi
        s0 = lo & s1
        a = sum((int(tt & m == 0)) << (6*i) for i, (m, _) in enumerate(lanes))
        b = sum((int(tt & m == m)) << (6*i) for i, (m, _) in enumerate(lanes))
        wires.append((tt, lo, hi, s0, s1, a, b, a | b))
    root_tts = [w[0] for w in wires]
    pz = binit - sum(w[7] for w in wires)
    k_eval, budget_eval, ls_eval = K, args.budget, 0
    if child is not None:
        fields = ['tt', 'lo', 'hi', 's0', 's1', 'a', 'b', 'c']
        if not args.actual_child:
            wires = [tuple(w[f] for f in fields) for w in child['wires']]
        pz, k_eval, budget_eval, ls_eval = (child.get('pz', 0), child['k'],
                                         child['budget'], child.get('ls', 0))
    if args.mode == 'literal' and not args.actual_child:
        assert pz & guard == guard
    lit = '[\n' + ',\n'.join('  ⟨' + ', '.join(map(str, w)) + '⟩' for w in wires) + '\n]'
    name = (f'KernelChild{args.child}' if child is not None else f'KernelRoot{args.mask}') + args.suffix
    if args.input_mask is not None or args.cell != (1 << 36)-1 or args.mode != 'literal' or args.actual_child:
        name += f'I{available_mask}M{M}K{K}_{args.mode}' + ('ActualChild' if args.actual_child else '')
    source = HERE / f'{name}.lean'
    claim = f'''theorem refuted : {args.function} true {M} {target} {M ^ target}
    {m60} {guard} {k_eval} {budget_eval} {ls_eval} {pz} wires = false := by
  decide +kernel'''
    imports = [args.module]
    prelude = f'def wires : List W := {lit}\n'
    if args.mode != 'literal' or args.actual_child:
        imports += ['BudgetInputDefs', 'BudgetSoundness']
        prelude = ''
        prelude += f'''open PEqualNP.Research.NotBudgetSoundness
def inputs : List Nat := {actual_I}
def lanes : List (Nat × Nat) := [{','.join(f'({m},{lb})' for m,lb in lanes)}]
def roots : List St := rootsNI inputs {M} {target} {K} lanes
def selectedRoots : List St := roots.filter (fun s => s.ws.map W.tt == {root_tts})
'''
        if args.root_index is not None:
            if args.root_index < 0:
                ap.error('--root-index must be nonnegative')
            prelude = prelude.replace(
                f'roots.filter (fun s => s.ws.map W.tt == {root_tts})',
                f'(roots.drop {args.root_index}).take 1')
    if args.actual_child:
        if k_eval != K - 1:
            ap.error('profile is not an immediate child of K')
        prelude += f'''def children : List (Nat × St) := selectedRoots.flatMap
  (fun s => kidsN true {M} {m60} {guard} {K-1} {args.budget} s)
def selectedChild : List (Nat × St) := (children.drop {args.child}).take 1
'''
        claim = f'''theorem root_present : selectedRoots.length = 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem child_present : selectedChild.length = 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refuted : selectedChild.all (fun s => !{args.function} true {M} {target}
    {M ^ target} {m60} {guard} {K-1} s.1 s.2.ls s.2.pz s.2.ws) = true := by
  decide +kernel'''
    elif args.mode == 'node':
        claim = f'theorem refuted : runNodeNI true inputs {M} {K} {args.budget} lanes = true := by\n  decide +kernel'
    elif args.mode in ('root', 'roots'):
        collection = 'selectedRoots' if args.mode == 'root' else 'roots'
        claim = ''
        if args.mode == 'root':
            claim += 'theorem root_present : selectedRoots.length = 1 := by decide +kernel\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
        claim += f'''theorem refuted : {collection}.all (fun s => !{args.function} true {M} {target}
    {M ^ target} {m60} {guard} {K} {args.budget} s.ls s.pz s.ws) = true := by
  decide +kernel'''
    if args.skip_check:
        claim = 'theorem imported_only : True := True.intro'
    source.write_text('\n'.join('import '+m for m in dict.fromkeys(imports)) + f'''

open PEqualNP.Outside.V_meta_125422__k13_aux
namespace PEqualNP.Research.{name}
{prelude}set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
{claim}
end PEqualNP.Research.{name}
''')
    if args.emit_only:
        receipt = dict(status='generated_not_checked', source=str(source), available_input_mask=available_mask, live_input_mask=args.mask, cell=M, k=K, budget=args.budget, mode=args.mode, actual_child=args.actual_child, exit_code=None, sha256=hashlib.sha256(source.read_bytes()).hexdigest())
        (HERE / f'{name}.json').write_text(json.dumps(receipt, indent=2)+'\n')
        print(json.dumps(receipt), flush=True)
        return
    cmd = [str(REPO / 'tools/build.sh'), '--lake', 'env', 'bash', '-c',
           'export LEAN_PATH="$PNP_BENCH_IMPORTS:$LEAN_PATH"; exec lean -j1 --root="$PNP_BENCH_MODULES" "$PNP_BENCH_SOURCE"']
    env = os.environ.copy()
    env['PATH'] = '/home/agent/.elan/bin:' + env['PATH']
    env['LAKE_ARTIFACT_CACHE'] = 'false'
    env['PNP_BENCH_MODULES'] = str(HERE)
    env['PNP_BENCH_IMPORTS'] = str(HERE)+':'+str(HERE.parent/'not-budget')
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
            try:
                code = p.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                code = p.wait()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt = dict(input_mask=args.mask, available_input_mask=available_mask, cell=M, mode=args.mode, actual_child=args.actual_child, lanes=len(lanes), live_wires=len(wires),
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

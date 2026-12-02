#!/usr/bin/env python3
"""Generate bounded runNodeNI certificate slices from a complete root profile.

Schema: M,target,K,budget,available_input_mask,lanes,roots.  Each root record
has root_index,calls,candidates,found:false and optional children; descendants
use child_index and may recursively contain children.  Native records schedule
work only.  All emitted claims use actual Lean rootsNI/kidsN lists.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

INPUTS = [63,4032,258048,16515072,1056964608,67645734912,
          1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
CELL = (1 << 36) - 1
TARGET = 13341038215
OPTIONS = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'


class Generator:
    def __init__(self, cfg, out, prefix, cap):
        self.cfg, self.out, self.prefix, self.cap = cfg, out, prefix, cap
        self.ns = 'PEqualNP.Research.' + prefix
        self.base = prefix + 'Base'
        self.defs, self.sources, self.blocks, self.pending = [], [], [], []

    def emit(self, suffix, imports, body, kind):
        name = self.prefix + suffix
        text = '\n'.join('import '+x for x in imports) + f'\n\nnamespace {self.ns}\n'
        text += '''open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

'''
        text += body + f'\nend {self.ns}\n'
        p = self.out / (name + '.lean')
        p.write_text(text)
        self.sources.append(dict(module=name, path=str(p), kind=kind,
                                 status='generated_not_checked',
                                 sha256=hashlib.sha256(text.encode()).hexdigest()))
        return name

    def tag(self, path):
        return 'R' + ''.join('_'+str(i) for i in path)

    def forest(self, path, nodes, k):
        """Return (merge module, theorem), or None for an incomplete subtree."""
        tag = self.tag(path)
        L = 'states' + tag
        if path:
            parent = 'states' + self.tag(path[:-1])
            i = path[-1]
            self.defs.append(f'''def {L} : List (Nat × St) :=
  (({parent}.drop {i}).take 1).flatMap
    (fun s => kidsN true cell m60 guard {k} s.1 s.2)
''')
        else:
            self.defs.append('''def allRootStates : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))
''')
            indices=self.cfg.get('selected_root_indices')
            if indices is not None:
                expr=' ++ '.join(f'((allRootStates.drop {i}).take 1)' for i in indices) or '[]'
                self.defs.append(f'def selectedStates : List (Nat × St) := {expr}\n')
                self.defs.append(f'def {L} : List (Nat × St) := selectedStates\n')
            else:
                self.defs.append(f'def {L} : List (Nat × St) := allRootStates\n')
        pieces, imports = [], [self.base]
        complete = True
        start = 0
        while start < len(nodes):
            node = nodes[start]
            if node['calls'] > self.cap:
                if k < 3 or 'children' not in node:
                    self.pending.append(dict(path=path+[start], k=k, calls=node['calls'],
                                             reason='oversized_base_case' if k < 3 else 'missing_children'))
                    complete = False
                    start += 1
                    continue
                children = node['children']
                if sum(c['calls'] for c in children) + 1 != node['calls']:
                    raise ValueError(f'{path+[start]}: calls do not partition into children plus one')
                result = self.forest(path+[start], children, k-1)
                if result is None:
                    complete = False
                    start += 1
                    continue
                child_module, child_proof = result
                childL = 'states' + self.tag(path+[start])
                proof = f'lift{tag}_{start}'
                body = OPTIONS + f'''theorem nonGoal{tag}_{start} :
    (({L}.drop {start}).take 1).all notGoal = true := by decide +kernel

theorem {proof} : (({L}.drop {start}).take 1).all (refuted {k}) = true := by
  exact expand_refuteN true cell target ngoal m60 guard {k-3}
    (({L}.drop {start}).take 1) nonGoal{tag}_{start} {child_proof}
'''
                module = self.emit(f'Lift{tag}_{start}', [self.base, child_module], body, 'expansion')
                pieces.append((start, 1, proof))
                imports.append(module)
                start += 1
                continue
            end, calls, candidates = start, 0, 0
            while end < len(nodes) and calls + nodes[end]['calls'] <= self.cap:
                calls += nodes[end]['calls']
                candidates += nodes[end].get('candidates', 0)
                end += 1
            count = end-start
            proof = f'slice{tag}_{start}_{count}'
            body = f'-- Native scheduling estimate: {calls} calls, {candidates} candidates.\n'
            body += OPTIONS + f'''theorem {proof} :
    (({L}.drop {start}).take {count}).all (refuted {k}) = true := by
  decide +kernel
'''
            module = self.emit(f'Slice{tag}_{start}_{count}', [self.base], body, 'kernel_slice')
            self.blocks.append(dict(path=path, start=start, count=count, k=k,
                                    calls=calls, candidates=candidates, module=module))
            pieces.append((start,count,proof))
            imports.append(module)
            start = end
        if not complete:
            return None
        count = len(nodes)
        proof = f'all{tag}'
        body = OPTIONS + f'theorem length{tag} : {L}.length = {count} := by decide +kernel\n\n'
        body += f'theorem {proof} : {L}.all (refuted {k}) = true := by\n'
        body += (f'  have tail_{count} : ({L}.drop {count}).all (refuted {k}) = true :=\n'
                 f'    all_drop_of_length_le {L} (refuted {k}) {count} (Nat.le_of_eq length{tag})\n')
        for start,count,leaf in reversed(pieces):
            body += (f'  have tail_{start} : ({L}.drop {start}).all (refuted {k}) = true :=\n'
                     f'    all_drop_take_merge {L} (refuted {k}) {start} {count} {leaf} tail_{start+count}\n')
        body += '  simpa only [List.drop_zero] using tail_0\n'
        return self.emit('Merge'+tag, imports, body, 'merge'), proof

    def finish(self, result):
        c = self.cfg
        inputs = [n for i,n in enumerate(INPUTS) if c['available_input_mask'] >> i & 1]
        lane_lit = '['+','.join(f'({m},{b})' for m,b in c['lanes'])+']'
        body = f'''def inputs : List Nat := {inputs}
def cell : Nat := {c['M']}
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := {c['K']}
def notBudget : Nat := {c['budget']}
def lanes : List (Nat × Nat) := {lane_lit}
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length
def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

'''+ '\n'.join(self.defs)
        if all('tt' in n for n in c['roots']):
            expected=[n['tt'] for n in c['roots']]
            body += '\n'+OPTIONS+f'''theorem profile_root_wires :
    statesR.map (fun s => s.2.ws.map W.tt) = {expected} := by decide +kernel
'''
        self.emit('Base', ['BudgetInputExpand', 'BudgetInputNode'], body, 'definitions')
        self.sources = [self.sources[-1]] + self.sources[:-1]
        final = None
        if result is not None:
            module, proof = result
            if c.get('selected_root_indices') is not None:
                body = f'''theorem selectedRootsRefuted :
    selectedStates.all (refuted gateCount) = true := by
  simpa only [statesR, gateCount] using {proof}
'''
                final=self.emit('All',[self.base,module],body,'selected_roots_final')
            else:
                body = OPTIONS + '''theorem nodeParameters :
    checkNodeI inputs cell target ngoal m60 guard (packedBInit gateCount lanes)
      gateCount lanes (mkInpwI inputs cell target lanes) = true := by
  decide +kernel

'''
                body += f'''set_option maxRecDepth 100000 in
theorem refutedNode : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  have hr : statesR.all (refuted gateCount) = true := by
    simpa only [gateCount] using {proof}
  have hc := nodeParameters
  dsimp only [statesR, allRootStates, refuted, target, ngoal, m60, guard] at hr hc
  have hf : refuted gateCount = (fun s : Nat × St =>
      !noptN true cell (TARGET_FULL &&& cell) (cell ^^^ (TARGET_FULL &&& cell))
        (2 ^ (mkPairs cell (TARGET_FULL &&& cell) (List.range NM)).length - 1)
        (packedGuard lanes.length) gateCount s.1 s.2.ls s.2.pz s.2.ws) := by
    funext s
    simp only [refuted, target, ngoal, m60, guard]
  rw [hf] at hr
  rw [runNodeNI_eq_tagged]
  simp only [Bool.and_eq_true]
  exact ⟨hc, hr⟩

theorem lowerBound
    (hL : ∀ p ∈ lanes, SubRefuteNI inputs p.1 (p.2 - 1) notBudget) :
    SubRefuteNI inputs cell gateCount notBudget :=
  prove_nodeNI true inputs hL refutedNode
'''
                final = self.emit('All', [self.base, module], body, 'final')
        manifest = dict(schema=1, identity={k:c[k] for k in
                        ['M','target','K','budget','available_input_mask','lanes']},
                        status='generated_not_checked', plan_complete=result is not None,
                        scope='selected_roots' if c.get('selected_root_indices') is not None else 'all_roots',
                        selected_root_indices=c.get('selected_root_indices'),
                        call_cap=self.cap, final_module=final,
                        modules_in_build_order=self.sources, kernel_slices=self.blocks,
                        pending=self.pending,
                        notes=['All coverage uses actual Lean rootsNI/kidsN lists.',
                               'Native profiles affect scheduling only.',
                               'No numerical compilation was launched.',
                               'lowerBound retains explicit lane-certificate premises.'])
        (self.out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
        (self.out/'build-order.txt').write_text('\n'.join(s['module'] for s in self.sources)+'\n')
        print(json.dumps(dict(out=str(self.out), plan_complete=result is not None,
                              modules=len(self.sources), slices=len(self.blocks), pending=len(self.pending))))


def validate_nodes(nodes, k, roots=False):
    for i,node in enumerate(nodes):
        if node.get('root_index' if roots else 'child_index') != i:
            raise ValueError('profile indices must be consecutive from zero in actual Lean order')
        if node.get('found') is not False or node.get('timeout', False):
            raise ValueError('profile node must explicitly be found=false without timeout')
        if not isinstance(node.get('calls'), int) or node['calls'] < 1:
            raise ValueError('profile node needs a positive recursive-call count')
        if 'k' in node and node['k'] != k:
            raise ValueError('remaining gate count mismatch')
        if 'children' in node:
            validate_nodes(node['children'], k-1)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('profile',type=Path)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--prefix',required=True)
    ap.add_argument('--max-calls',type=int,default=750)
    ap.add_argument('--root-indices',help='Optional comma-separated zero-based actual rootsNI indices')
    a = ap.parse_args()
    if not re.fullmatch('[A-Z][A-Za-z0-9_]*',a.prefix) or not 1 <= a.max_calls <= 750:
        ap.error('valid module prefix and 1..750 call cap required')
    c = json.loads(a.profile.read_text())
    if not 0 <= c['M'] <= CELL or c['target'] != TARGET & c['M']:
        ap.error('mask/target mismatch')
    if not 0 <= c['K'] <= 30 or c['budget'] < 0 or not 0 <= c['available_input_mask'] < 4096:
        ap.error('invalid K, budget, or available input mask')
    if any(m & c['M'] != m or not 1 <= b <= 31 for m,b in c['lanes']):
        ap.error('incompatible lane')
    if a.root_indices is not None:
        indices=[int(x) for x in a.root_indices.split(',') if x]
        if not indices or len(indices)!=len(set(indices)) or min(indices)<0:
            ap.error('root indices must be distinct nonnegative integers')
        roots={x['root_index']:x for x in c['roots']}
        if any(i not in roots for i in indices):
            ap.error('profile does not contain every selected root')
        c['selected_root_indices']=indices
        c['roots']=[dict(roots[i],root_index=j,actual_root_index=i) for j,i in enumerate(indices)]
    validate_nodes(c['roots'],c['K'],True)
    a.out = a.out.resolve()
    a.out.mkdir(parents=True,exist_ok=True)
    if list(a.out.glob(a.prefix+'*.lean')) or list(a.out.glob(a.prefix+'*.olean')):
        ap.error('choose a fresh output directory; refusing stale module reuse')
    g = Generator(c,a.out,a.prefix,a.max_calls)
    g.finish(g.forest([],c['roots'],c['K']))


if __name__ == '__main__':
    main()

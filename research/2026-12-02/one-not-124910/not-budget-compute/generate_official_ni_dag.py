#!/usr/bin/env python3
"""Render a frozen native plan into actual, still-uncompiled kernel obligations."""

import argparse
import hashlib
import json
from pathlib import Path

P = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("--dag", type=Path, required=True)
ap.add_argument("--output", type=Path, required=True)
ap.add_argument("--namespace", required=True)
ap.add_argument("--without-main", action="store_true")
args = ap.parse_args()
d = json.loads(args.dag.read_text())
I = d["available_input_mask"]
all_inputs = [63 << (6*r) for r in range(6)] + [sum(1 << (6*r+c) for r in range(6)) for c in range(6)]
inputs = [x for i,x in enumerate(all_inputs) if I & (1 << i)]
names = {x["id"]: "ni_" + str(i) for i,x in enumerate(d["new_nodes"])}
mirrors = any(x["mirrored"] for x in d["checked_global_refs"])
old_nodes = {x['name']: x for x in json.loads((P / 'nodes.json').read_text())} if mirrors else {}
for x in d["checked_global_refs"]:
    names[x["id"]] = "ni_old_" + x["id"]

def lanes_text(lanes):
    return "[" + ",".join(f"({x['M']},{x['lower']})" for x in lanes) + "]"

def lane_proof(lanes):
    result = "ball_nil"
    for lane in reversed(lanes):
        result = f"(ball_cons {names[lane['id']]} {result})"
    return result

out = ["import BudgetInputTransport\n" + ("import RowSymmetry\n" if mirrors else ""), f"namespace {args.namespace}\n",
       "open PEqualNP.Outside.V_meta_125422__k13_aux\n",
       "open PEqualNP.Research.NotBudgetSoundness\n",
       f"def ni_inputs : List Nat := {inputs}\n"]
if d["checked_global_refs"]:
    out.append("theorem ni_inputs_sub : ni_inputs ⊆ INP_ALL := by decide +kernel\n")
for x in d["checked_global_refs"]:
    statement = f"theorem {names[x['id']]} : SubRefuteNI ni_inputs {x['M']} {x['lower']-1} 1 :=\n"
    if x["mirrored"]:
        old = old_nodes[x['source']]
        assert old['K'] == x['lower'] - 1
        out.append(statement + "by\n  refine SubRefuteNI_of_SubRefute ni_inputs_sub ?_\n"
                   f"  have hm : PEqualNP.Research.RowSymmetry.swapRows35 {old['M']} = {x['M']} := by decide +kernel\n"
                   "  simpa only [hm] using\n"
                   f"    PEqualNP.Research.RowSymmetry.SubRefute_swapRows35 {x['source']}\n")
    else:
        out.append(statement + f"  SubRefuteNI_of_SubRefute ni_inputs_sub {x['source']}\n")

available = {x['id'] for x in d['checked_global_refs']}
for i,x in enumerate(d["new_nodes"]):
    assert x['I'] == I and x['budget'] == 1
    assert x['native_receipt']['found'] is False and not x['native_receipt']['timeout']
    assert set(x['dependencies']) <= available, (x['id'],set(x['dependencies'])-available)
    assert [z['id'] for z in x['lanes']] == x['dependencies']
    out.append(f"def ni_lanes_{i} : List (Nat × Nat) := {lanes_text(x['lanes'])}\n"
               "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               f"theorem ni_{i} : SubRefuteNI ni_inputs {x['M']} {x['K']} 1 :=\n"
               f"  prove_nodeNI true ni_inputs (lanes := ni_lanes_{i})\n"
               f"    {lane_proof(x['lanes'])} (by decide +kernel)\n")
    available.add(x['id'])

main = d['main']
assert set(main['dependencies']) <= available
out.append(f"def ni_main_lanes : List (Nat × Nat) := {lanes_text(main['lanes'])}\n"
           "theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,\n"
           "    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=\n"
           f"  {lane_proof(main['lanes'])}\n")
if not args.without_main:
    out.append("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               f"theorem ni_main : SubRefuteNI ni_inputs {main['M']} {main['K']} 1 :=\n"
               "  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)\n")
out.append(f"end {args.namespace}\n")
text = "\n".join(out)
args.output.parent.mkdir(parents=True, exist_ok=True)
args.output.write_text(text)
report = dict(dag=str(args.dag.resolve()), dag_sha256=hashlib.sha256(args.dag.read_bytes()).hexdigest(),
              output=str(args.output.resolve()), source_sha256=hashlib.sha256(text.encode()).hexdigest(),
              bytes=len(text.encode()), namespace=args.namespace, available_input_mask=I,
              nodes=len(d['new_nodes']), old_refs=len(d['checked_global_refs']),
              required_support_modules=['BudgetInputTransport'] + (['RowSymmetry'] if mirrors else []),
              includes_main=not args.without_main,
              expected_native_calls=(sum(x['native_calls'] for x in d['new_nodes'])
                                     if args.without_main else d['total_new_calls']),
              status='generated_uncompiled_kernel_obligations_no_Lean_claim')
args.output.with_suffix('.generation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

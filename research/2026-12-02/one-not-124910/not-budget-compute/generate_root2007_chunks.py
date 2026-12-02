#!/usr/bin/env python3
"""Generate, but do not run, bounded kernel certificates for root 2007.

The native profiles schedule contiguous slices.  Every generated theorem uses
the actual Lean rootsN/kidsN list; list lengths and the final take/drop merge
are checked in Lean.  Missing or oversized grandchildren are recorded as
blockers, and no unfinished theorem, axiom, or `sorry` is emitted.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path
from typing import Any


NS = "PEqualNP.Research.Root2007Chunks"
EXTRA_LANES = [(68702961663, 13), (1073741823, 13), (33814345695, 13)]
IDENTITY = {"M": 68719476735, "target": 13341038215,
            "K": 13, "budget": 1, "input_mask": 2007}
SCOPED = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"


def read_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text())


def validate_children(children: list[dict[str, Any]], k: int, where: str) -> None:
    for i, child in enumerate(children):
        if child.get("child_index") != i:
            raise ValueError(f"{where}: child indices must be consecutive from zero")
        if child.get("k") != k:
            raise ValueError(f"{where}/{i}: expected remaining gate count {k}")
        if child.get("found") is not False:
            raise ValueError(f"{where}/{i}: profile must explicitly report found=false")
        if not isinstance(child.get("calls"), int) or child["calls"] < 1:
            raise ValueError(f"{where}/{i}: missing positive call count")
        if not isinstance(child.get("candidates"), int) or child["candidates"] < 0:
            raise ValueError(f"{where}/{i}: missing nonnegative candidate count")
        if child.get("budget") not in (0, 1):
            raise ValueError(f"{where}/{i}: remaining budget must be zero or one")


def groups(children: list[dict[str, Any]], max_calls: int) -> list[dict[str, Any]]:
    """Pack consecutive light children; leave each heavy child as one group."""
    result: list[dict[str, Any]] = []
    start = 0
    while start < len(children):
        if children[start]["calls"] > max_calls:
            result.append({"start": start, "count": 1, "heavy": True,
                           "calls": children[start]["calls"],
                           "candidates": children[start]["candidates"]})
            start += 1
            continue
        end = start
        calls = candidates = 0
        while end < len(children) and calls + children[end]["calls"] <= max_calls:
            calls += children[end]["calls"]
            candidates += children[end]["candidates"]
            end += 1
        result.append({"start": start, "count": end - start, "heavy": False,
                       "calls": calls, "candidates": candidates})
        start = end
    return result


class Generator:
    def __init__(self, out: Path, prefix: str, max_calls: int,
                 lane_module: str | None, lane_constant: str | None):
        self.out = out
        self.prefix = prefix
        self.max_calls = max_calls
        self.lane_module = lane_module
        self.lane_constant = lane_constant
        self.modules: list[dict[str, Any]] = []
        self.blocks: list[dict[str, Any]] = []
        self.blockers: list[dict[str, Any]] = []

    def emit(self, suffix: str, imports: list[str], body: str, kind: str) -> str:
        module = self.prefix + suffix
        source = "\n".join("import " + s for s in imports)
        source += f"\n\nnamespace {NS}\n\n"
        source += "open PEqualNP.Outside.V_meta_125422__k13_aux\n"
        source += "open PEqualNP.Research.NotBudgetCompute\n"
        source += "open PEqualNP.Research.NotBudgetSoundness\n\n"
        source += body.rstrip() + f"\n\nend {NS}\n"
        path = self.out / (module + ".lean")
        path.write_text(source)
        self.modules.append({"module": module, "path": str(path), "kind": kind,
                             "status": "generated_not_checked",
                             "sha256": hashlib.sha256(source.encode()).hexdigest()})
        return module

    def base(self, lanes: list[tuple[int, int]], child_count: int) -> str:
        literal = "[" + ",".join(f"({m},{k})" for m, k in lanes) + "]"
        lane_definition = self.lane_constant or literal
        body = f"""-- All numeric certificates refer to the actual Lean lists below.
-- Native order and call counts are only performance estimates.
def lanes : List (Nat × Nat) := {lane_definition}

"""
        body += """def target : Nat := TARGET_FULL &&& CELL_FULL

def ngoal : Nat := CELL_FULL ^^^ target
def m60 : Nat := 2 ^ (mkPairs CELL_FULL target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length

def rootStates : List (Nat × St) :=
  (rootsN CELL_FULL target 13 lanes).map (fun s => (1, s))

def children : List (Nat × St) :=
  rootStates.flatMap (fun s => kidsN true CELL_FULL m60 guard 12 s.1 s.2)

def parentStates (i : Nat) : List (Nat × St) := (children.drop i).take 1

def grandchildren (i : Nat) : List (Nat × St) :=
  (parentStates i).flatMap (fun s => kidsN true CELL_FULL m60 guard 11 s.1 s.2)

def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true CELL_FULL target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws

"""
        body += SCOPED + f"theorem lanes_match_profile : lanes = {literal} := by\n  decide +kernel\n\n"
        body += "theorem target_match_profile : target = 13341038215 := by\n  decide +kernel\n\n"
        body += SCOPED + "theorem roots_count : rootStates.length = 1 := by\n  decide +kernel\n\n"
        body += SCOPED + """theorem roots_input_mask :
    rootStates.map (fun s => s.2.ws.map W.tt) =
      [((INP_ALL.zipIdx).filter (fun s => (2007 : Nat).testBit s.2)).map Prod.fst] := by
  decide +kernel

"""
        body += SCOPED + f"theorem children_count : children.length = {child_count} := by\n  decide +kernel\n\n"
        body += SCOPED + "theorem roots_notGoal : rootStates.all notGoal = true := by\n  decide +kernel\n"
        imports = ["BudgetExpandAssembly"]
        if self.lane_module:
            imports.append(self.lane_module)
        return self.emit("Base", imports, body, "search_free_preflight")

    def leaf(self, base: str, expr: str, k: int, group: dict[str, Any],
             parent: int | None) -> tuple[str, str]:
        start, count = group["start"], group["count"]
        tag = "Child" if parent is None else f"Grand{parent:03d}"
        suffix = f"{tag}Slice{start:03d}N{count:03d}"
        theorem = f"{tag[0].lower() + tag[1:]}Slice_{start}_{count}"
        body = (f"-- Native estimate: {group['calls']} recursive calls, "
                f"{group['candidates']} candidates.\n")
        body += SCOPED + f"theorem {theorem} :\n"
        body += f"    (({expr}).drop {start} |>.take {count}).all (refuted {k}) = true := by\n"
        body += "  decide +kernel\n"
        module = self.emit(suffix, [base], body, "kernel_slice")
        self.blocks.append({"parent_child_index": parent, "k": k, **group,
                            "module": module, "theorem": f"{NS}.{theorem}"})
        return module, theorem

    @staticmethod
    def merged_all(expr: str, k: int, count: int, count_theorem: str,
                   pieces: list[tuple[dict[str, Any], str]], name: str) -> str:
        body = f"theorem {name} : ({expr}).all (refuted {k}) = true := by\n"
        body += (f"  have tail_{count} : (({expr}).drop {count}).all (refuted {k}) = true :=\n"
                 f"    all_drop_of_length_le ({expr}) (refuted {k}) {count}\n"
                 f"      (Nat.le_of_eq {count_theorem})\n")
        for group, proof in reversed(pieces):
            start, size = group["start"], group["count"]
            body += (f"  have tail_{start} : (({expr}).drop {start}).all (refuted {k}) = true :=\n"
                     f"    all_drop_take_merge ({expr}) (refuted {k}) {start} {size}\n"
                     f"      {proof} tail_{start + size}\n")
        body += "  simpa only [List.drop_zero] using tail_0\n"
        return body

    def parent(self, base: str, index: int, profile: dict[str, Any]) -> tuple[str, str] | None:
        children = profile["children"]
        expr = f"grandchildren {index}"
        pieces: list[tuple[dict[str, Any], str]] = []
        imports = [base]
        complete = True
        for group in groups(children, self.max_calls):
            if group["heavy"]:
                self.blockers.append({"reason": "grandchild_exceeds_call_cap",
                                      "parent_child_index": index,
                                      "grandchild_index": group["start"], **group})
                complete = False
                continue
            module, proof = self.leaf(base, expr, 11, group, index)
            imports.append(module)
            pieces.append((group, proof))
        if not complete:
            return None
        count_name = f"grandchildren_{index}_count"
        all_name = f"grandchildren_{index}_refuted"
        parent_name = f"parent_{index}_refuted"
        body = SCOPED + f"theorem {count_name} : ({expr}).length = {len(children)} := by\n  decide +kernel\n\n"
        body += self.merged_all(expr, 11, len(children), count_name, pieces, all_name) + "\n"
        body += SCOPED + f"theorem parent_{index}_notGoal : (parentStates {index}).all notGoal = true := by\n  decide +kernel\n\n"
        body += f"theorem {parent_name} : (parentStates {index}).all (refuted 12) = true := by\n"
        body += ("  exact expand_refuteN true CELL_FULL target ngoal m60 guard 9\n"
                 f"    (parentStates {index}) parent_{index}_notGoal {all_name}\n")
        module = self.emit(f"Parent{index:03d}Merge", imports, body, "parent_merge")
        return module, parent_name

    def final(self, base: str, pieces: list[tuple[dict[str, Any], str]],
              imports: list[str], count: int) -> str:
        body = self.merged_all("children", 12, count, "children_count", pieces, "children_refuted")
        body += """
theorem roots_refuted : rootStates.all (refuted 13) = true := by
  exact expand_refuteN true CELL_FULL target ngoal m60 guard 10
    rootStates roots_notGoal children_refuted

"""
        body += SCOPED + """theorem checkNode_main :
    checkNode CELL_FULL target ngoal m60 guard (packedBInit 13 lanes)
      13 lanes (mkInpw CELL_FULL target lanes) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem runNodeN_main : runNodeN true CELL_FULL 13 1 lanes = true := by
  rw [runNodeN_eq_tagged]
  simp only [Bool.and_eq_true]
  exact ⟨checkNode_main, roots_refuted⟩
"""
        return self.emit("All", [base, *imports], body, "final_merge")


def main() -> None:
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", type=Path, default=here / "root2007-children.json")
    parser.add_argument("--selected", type=Path, default=here / "root2007-selected-lanes.json")
    parser.add_argument("--grandchildren", type=Path,
                        help="Optional {'parents': [{parent_child_index, children: [...]}]} JSON")
    parser.add_argument("--out", type=Path, default=here / "root2007-chunks")
    parser.add_argument("--prefix", default="Root2007Chunk")
    parser.add_argument("--lane-module", help="Optional module defining the lane list")
    parser.add_argument("--lane-constant", help="Optional fully qualified lane-list constant")
    parser.add_argument("--max-calls", type=int, default=750)
    args = parser.parse_args()
    if not 1 <= args.max_calls <= 750:
        parser.error("--max-calls must be between 1 and 750 under the current memory budget")
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", args.prefix):
        parser.error("--prefix must be an ASCII Lean module identifier beginning with a capital")
    if bool(args.lane_module) != bool(args.lane_constant):
        parser.error("--lane-module and --lane-constant must be supplied together")
    for name in (args.lane_module, args.lane_constant):
        if name and not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name):
            parser.error("invalid Lean module or constant identifier")
    profile, selected = read_json(args.profile), read_json(args.selected)
    for key, value in IDENTITY.items():
        if profile.get(key) != value:
            parser.error(f"profile identity mismatch: {key}")
    if "selected" in selected:
        lanes = [(p["M"], p["lower"]) for p in selected["selected"]]
        names = [p["source"] for p in selected["selected"]]
    else:
        lanes = [tuple(p) for p in selected["lanes"]]
        names = selected["names"]
    full_lanes = lanes + [p for p in EXTRA_LANES if p not in lanes]
    profiled_lanes = [tuple(p) for p in profile["lanes"]]
    if profiled_lanes not in (lanes, full_lanes):
        parser.error("profile lanes must match the selected order, optionally with the three extra lanes")
    if profile["lane_sources"][:len(names)] != names:
        parser.error("selected lane theorem names do not match the native profile")
    children = profile["children"]
    validate_children(children, 12, "root")
    grandchildren: dict[int, dict[str, Any]] = {}
    if args.grandchildren:
        for parent in read_json(args.grandchildren)["parents"]:
            index = parent["parent_child_index"]
            if not isinstance(index, int) or not 0 <= index < len(children) or index in grandchildren:
                parser.error("invalid or repeated parent_child_index")
            validate_children(parent["children"], 11, f"parent {index}")
            if sum(c["calls"] for c in parent["children"]) + 1 != children[index]["calls"]:
                parser.error(f"parent {index}: child call counts do not partition the parent profile")
            grandchildren[index] = parent
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    # Refuse to mix independent generations: stale .olean files must not make a
    # partial plan look complete after lane lists or boundaries have changed.
    if list(args.out.glob(args.prefix + "*.lean")) or list(args.out.glob(args.prefix + "*.olean")):
        parser.error("output already contains modules with this prefix; choose a fresh output directory")
    gen = Generator(args.out, args.prefix, args.max_calls, args.lane_module, args.lane_constant)
    base = gen.base(full_lanes, len(children))
    pieces: list[tuple[dict[str, Any], str]] = []
    imports: list[str] = []
    for group in groups(children, args.max_calls):
        if group["heavy"]:
            index = group["start"]
            if index not in grandchildren:
                gen.blockers.append({"reason": "missing_grandchildren_profile",
                                     "parent_child_index": index, **group})
                continue
            result = gen.parent(base, index, grandchildren[index])
            if result is None:
                continue
            module, proof = result
        else:
            module, proof = gen.leaf(base, "children", 12, group, None)
        imports.append(module)
        pieces.append((group, proof))
    final_module = None
    if not gen.blockers:
        final_module = gen.final(base, pieces, imports, len(children))
    manifest = {"schema": 2, "identity": IDENTITY, "lanes": full_lanes,
                "max_calls_per_kernel_slice": args.max_calls,
                "native_total_calls": 1 + sum(c["calls"] for c in children),
                "native_total_candidates": sum(c["candidates"] for c in children),
                "status": "generated_not_checked", "plan_complete": not gen.blockers,
                "final_module": final_module, "final_theorem": f"{NS}.runNodeN_main" if final_module else None,
                "profile": str(args.profile.resolve()),
                "grandchildren_profile": str(args.grandchildren.resolve()) if args.grandchildren else None,
                "modules_in_build_order": gen.modules, "kernel_slices": gen.blocks,
                "blockers": gen.blockers,
                "notes": ["No Lean build or numeric search was launched by this script.",
                          "All generated declarations use actual Lean rootsN/kidsN list slices.",
                          "Native call counts and ordering are scheduling hints, never proof premises.",
                          "The full certificate additionally needs the three new lane lower bounds.",
                          "A complete generated plan is not a checked proof."]}
    (args.out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (args.out / "build-order.txt").write_text("\n".join(m["module"] for m in gen.modules) + "\n")
    print(json.dumps({"out": str(args.out), "plan_complete": not gen.blockers,
                      "modules": len(gen.modules), "kernel_slices": len(gen.blocks),
                      "blocked_parents_or_grandchildren": len(gen.blockers),
                      "final_module": final_module}, indent=2))


if __name__ == "__main__":
    main()

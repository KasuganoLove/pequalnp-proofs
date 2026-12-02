#!/usr/bin/env python3
"""Assemble a single-file candidate without changing any verified source module.

The default result is deliberately conditional on an explicit computation proof.
An official final theorem is emitted only when a certificate fragment is supplied.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path


WORKSPACE = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
REPO_LEAN = WORKSPACE / "pequalnp-proofs/lean"
TARGET = "PEqualNP.Outside.V_meta_124910__k14_aux"
MAIN = "PEqualNP.Outside.V_meta_124910__k14"
OLD_BASE = "PEqualNP.Outside.V_meta_125422__k13_aux"
OLD_BUDGET = "PEqualNP.Outside.NotBudgetResearch"
OLD_SEARCH = "PEqualNP.Research.NotBudgetSoundness"
OLD_COMPUTE = "PEqualNP.Research.NotBudgetCompute"
MAPPINGS = {
    OLD_BASE: TARGET + ".Base",
    OLD_BUDGET: TARGET + ".Budget",
    OLD_SEARCH: TARGET + ".Search",
    OLD_COMPUTE: TARGET + ".Compute",
    "PEqualNP.Research.SemanticFlatLane": TARGET + ".SemanticFlatLane",
    "PEqualNP.Research.RowSymmetry": TARGET + ".RowSymmetry",
}
MODULES = [
    "pnp-dec2/not-budget/NotBudget.lean",
    "pnp-dec2/not-budget/ZeroBudget.lean",
    "pnp-dec2/not-budget/NumericalZeroBudget.lean",
    "pnp-dec2/not-budget/GateBudget.lean",
    "pnp-dec2/not-budget-compute/BudgetCompute.lean",
    "pnp-dec2/not-budget/NotBudgetBaseCases.lean",
    "pnp-dec2/not-budget/BudgetSoundness.lean",
    "pnp-dec2/not-budget/BudgetSearch.lean",
    "pnp-dec2/not-budget/BudgetNode.lean",
    "pnp-dec2/not-budget/BudgetProjection.lean",
    "pnp-dec2/not-budget/BudgetReachSnoc.lean",
    "pnp-dec2/not-budget/BudgetLaneInvariant.lean",
    "pnp-dec2/not-budget/BudgetLaneSoundness.lean",
    "pnp-dec2/not-budget/BudgetLaneSearch.lean",
    "pnp-dec2/not-budget/BudgetLaneNode.lean",
    "pnp-dec2/not-budget-compute/RowSymmetry.lean",
    "pnp-dec2/not-budget/BudgetRowSymmetry.lean",
]
NEW_LANES = [(68702961663, 13), (1073741823, 13), (33814345695, 13)]


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def remap(text: str) -> str:
    for old, new in MAPPINGS.items():
        text = text.replace(old, new)
    return text


def strip_imports(text: str) -> str:
    return re.sub(r"^import\s+[^\n]+\n", "", text, flags=re.M).strip() + "\n"


def code_without_comments(text: str) -> str:
    """Preserve line boundaries while removing nested Lean block/line comments."""
    out = []
    pos = 0
    depth = 0
    while pos < len(text):
        if depth:
            if text.startswith("/-", pos):
                depth += 1
                pos += 2
            elif text.startswith("-/", pos):
                depth -= 1
                pos += 2
            else:
                out.append("\n" if text[pos] == "\n" else " ")
                pos += 1
        elif text.startswith("/-", pos):
            depth = 1
            out.append("  ")
            pos += 2
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            if end < 0:
                break
            out.append(" " * (end - pos))
            pos = end
        else:
            out.append(text[pos])
            pos += 1
    if depth:
        raise ValueError("Unclosed Lean block comment")
    return "".join(out)


def plain_module(text: str) -> str:
    """Use explicit gate equality; do not carry commands or prose into the proof."""
    text = re.sub(r"^attribute \[local instance\] lineDegreeGateOpDecEq\s*\n", "", text, flags=re.M)
    text = text.replace(
        "decide (g.op = GateOp.not)",
        "@decide (g.op = GateOp.not) "
        "(PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq g.op GateOp.not)",
    )
    text = code_without_comments(strip_imports(text))
    text = "\n".join(line.rstrip() for line in text.splitlines())
    return re.sub(r"\n{3,}", "\n\n", text).strip() + "\n"


def under_one_namespace(text: str) -> str:
    """Nest module fragments under one outer helper block, without renaming terms."""
    text = remap(text)
    text = re.sub(r"^(namespace|end) " + re.escape(TARGET) + r"\s*\n", "", text, flags=re.M)
    text = re.sub(r"^(namespace|end) " + re.escape(TARGET) + r"\.", r"\1 ", text, flags=re.M)
    return text


def minimal_research_module(path: Path, text: str) -> str:
    """Keep shared definitions while replacing the obsolete proof chain by NN."""
    if path.name == "BudgetSoundness.lean":
        return text[:text.index("\nlemma step_kidsN ")] + f"\nend {OLD_SEARCH}\n"
    if path.name == "BudgetSearch.lean":
        return text[:text.index("\n-- Base-case assumptions")] + f"\nend {OLD_SEARCH}\n"
    if path.name == "BudgetNode.lean":
        return (
            text[:text.index("\ntheorem prove_submatN ")]
            + "\n" + text[text.index("theorem oneNotLower14_of_refute "):]
        )
    return text


def helper_prelude(nodes: list[dict]) -> str:
    lanes = ",".join(f"({node['M']},{node['K'] + 1})" for node in nodes)
    new_lanes = ",".join(f"({mask},{bound})" for mask, bound in NEW_LANES)
    checked = OLD_BASE + ".ball_nil"
    for node in reversed(nodes):
        checked = f"{OLD_BASE}.ball_cons {OLD_BASE}.{node['name']} ({checked})"
    return f"""namespace {TARGET}

def oldLanes : List (Nat × Nat) := [{lanes}]

def newLanes : List (Nat × Nat) := [{new_lanes}]

def allLanes : List (Nat × Nat) := oldLanes ++ newLanes

set_option maxRecDepth 100000 in
theorem oldLanes_checked : ∀ p ∈ oldLanes,
    {OLD_BASE}.SubRefute p.1 (p.2 - 1) :=
  {checked}

theorem oldLanes_budget_checked (budget : Nat) : ∀ p ∈ oldLanes,
    {OLD_SEARCH}.SubRefuteN p.1 (p.2 - 1) budget := by
  intro p hp
  exact {OLD_SEARCH}.SubRefuteN_of_SubRefute (oldLanes_checked p hp)

theorem allLanes_checked
    (hNewLanes : ∀ p ∈ newLanes, {OLD_SEARCH}.SubRefuteN p.1 (p.2 - 1) 1) :
    ∀ p ∈ allLanes, {OLD_SEARCH}.SubRefuteN p.1 (p.2 - 1) 1 := by
  intro p hp
  rcases List.mem_append.mp hp with hold | hnew
  · exact oldLanes_budget_checked 1 p hold
  · exact hNewLanes p hnew

def upper14 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [9, 0]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 13]⟩,
    ⟨.or, [2, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [16, 7]⟩,
    ⟨.or, [6, 17]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [19, 17]⟩,
    ⟨.and, [14, 20]⟩, ⟨.and, [18, 12]⟩, ⟨.or, [21, 22]⟩,
    ⟨.and, [6, 15]⟩, ⟨.or, [24, 23]⟩], 25⟩

theorem upper14_fanin : PEqualNP.MetaComplexity.FanInTwo upper14 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, upper14]

theorem upper14_earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upper14 := by
  decide

theorem upper14_notCount : PEqualNP.NotBracket.notCount upper14 ≤ 1 := by
  decide

theorem upper14_size : upper14.size ≤ 14 := by
  decide

set_option maxRecDepth 65536 in
theorem upper14_rep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 13341038215 (6 * i.val + j.val)) upper14 := by
  decide +kernel

end {TARGET}
"""


def helper_proof(template: str, lane_certificate_lemma: str | None) -> str:
    hypothesis = "" if lane_certificate_lemma else (
        f"    (hNewLanes : ∀ p ∈ newLanes, {OLD_SEARCH}.SubRefuteN p.1 (p.2 - 1) 1)\n"
    )
    certified_lanes = lane_certificate_lemma or "hNewLanes"
    return f"""namespace {TARGET}

theorem exact14_of_computation
{hypothesis}\
    (hBoolean : {OLD_COMPUTE}.runNodeN true {OLD_BASE}.CELL_FULL 13 1 allLanes = true) :
    {template} := by
  refine ⟨⟨upper14, upper14_fanin, upper14_earlier, upper14_notCount,
    upper14_size, upper14_rep⟩, ?_⟩
  intro C hF _hEarlier hNot hRep
  exact {OLD_SEARCH}.oneNotLower14_of_refute
    ({OLD_SEARCH}.prove_nodeNN true (allLanes_checked {certified_lanes}) hBoolean) C hF hNot hRep

end {TARGET}
"""


def compliance(text: str, allowed_imports: list[str], has_final: bool) -> dict:
    code = code_without_comments(text)
    imports = re.findall(r"^import\s+([^\n]+)$", code, flags=re.M)
    options = re.findall(r"^set_option\s+(\S+)\s+([^\n]+)$", code, flags=re.M)
    scopes = []
    namespaces = []
    scope_errors = []
    for number, line in enumerate(code.splitlines(), 1):
        opened = re.fullmatch(r"(namespace|section)\s+(\S+)\s*", line)
        closed = re.fullmatch(r"end(?:\s+(\S+))?\s*", line)
        if opened:
            kind, name = opened.groups()
            prefix = next((s[2] for s in reversed(scopes) if s[0] == "namespace"), "")
            full = name if name.startswith("PEqualNP.") or not prefix else prefix + "." + name
            scopes.append((kind, name, full))
            if kind == "namespace":
                namespaces.append(full)
        elif closed:
            name = closed.group(1)
            if not name or not scopes or scopes[-1][1] != name:
                scope_errors.append({"line": number, "end": name})
            elif scopes:
                scopes.pop()
    if scopes:
        scope_errors.append({"unclosed_scopes": scopes})
    forbidden = re.findall(
        r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|attribute|initialize|macro|syntax|elab)\b|^\s*#\w+",
        code, flags=re.M,
    )
    non_scoped_options = [
        (name, value) for name, value in options
        if name not in {"maxRecDepth", "maxHeartbeats", "synthInstance.maxSize", "synthInstance.maxHeartbeats"}
        or re.fullmatch(r"[0-9]+ in", value.strip()) is None
    ]
    body_start = re.search(r"^(?:namespace|section|def|theorem|lemma|open)\b", code, flags=re.M)
    late_imports = [] if body_start is None else re.findall(
        r"^import\s+([^\n]+)$", code[body_start.start():], flags=re.M
    )
    result = {
        "utf8_bytes": len(text.encode("utf-8")),
        "limit_bytes": 512 * 1024,
        "within_size_limit": len(text.encode("utf-8")) <= 512 * 1024,
        "imports": imports,
        "unapproved_imports": sorted(set(imports) - set(allowed_imports)),
        "late_imports": late_imports,
        "namespace_roots": sorted(set(namespaces)),
        "foreign_namespaces": [n for n in namespaces if not n.startswith(TARGET)],
        "scope_errors": scope_errors,
        "non_scoped_or_unapproved_options": non_scoped_options,
        "option_count": len(options),
        "forbidden_tokens": forbidden,
        "string_literal_marker_present": '"' in code,
        "official_final_theorem_present": bool(re.search(r"^theorem " + re.escape(MAIN) + r"\s*:", code, re.M)),
        "mode": "certificate supplied" if has_final else "conditional helper only; no official final theorem",
    }
    result["static_checks_pass"] = all([
        result["within_size_limit"], not result["unapproved_imports"], not late_imports,
        not result["foreign_namespaces"], not scope_errors, not non_scoped_options, not forbidden,
        not result["string_literal_marker_present"],
        result["official_final_theorem_present"] == has_final,
    ])
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "V_meta_124910__k14.lean")
    parser.add_argument("--extra-module", type=Path, action="append", default=[])
    parser.add_argument("--lane-selection", type=Path,
                        default=WORKSPACE / "pnp-dec2/not-budget-compute/root2007-selected-lanes.json")
    parser.add_argument("--lane-certificate", type=Path)
    parser.add_argument("--lane-certificate-lemma", default=TARGET + ".newLanes_checked")
    parser.add_argument("--certificate", type=Path)
    parser.add_argument("--certificate-lemma", default=TARGET + ".computation_checked")
    parser.add_argument("--compile", action="store_true")
    args = parser.parse_args()
    if args.certificate and not args.lane_certificate:
        parser.error("An official final theorem requires both --lane-certificate and --certificate")
    row = json.loads((WORKSPACE / "pnp-dec2/lease-L-meta-124910.json").read_text())["gap"]
    template = row["template"].replace("@@VALUE@@", "14")
    all_nodes = json.loads((WORKSPACE / "pnp-dec2/not-budget-compute/nodes.json").read_text())
    by_name = {node["name"]: node for node in all_nodes if re.fullmatch(r"sub_\d+", node["name"])}
    assert set(by_name) == {f"sub_{i}" for i in range(167)}
    selection = json.loads(args.lane_selection.read_text())
    nodes = [by_name[name] for name in selection["names"]]
    assert selection["indices"] == [int(node["name"][4:]) for node in nodes]
    assert selection["lanes"] == [[node["M"], node["K"] + 1] for node in nodes]
    assert len(nodes) == len(set(selection["names"]))
    manifest = []

    def read_module(path: Path) -> str:
        data = path.read_bytes()
        manifest.append({"path": str(path), "bytes": len(data), "sha256": digest(data)})
        return data.decode("utf-8")

    baseline = read_module(WORKSPACE / "dec2-V_meta_125422__k13.lean")
    cutoff = baseline.index("\nsection Wit\n")
    baseline = baseline[:cutoff] + f"\nend {OLD_BASE}\n"
    chunks = [baseline]
    chunks.extend(minimal_research_module(WORKSPACE / module, read_module(WORKSPACE / module))
                  for module in MODULES)
    chunks.extend(read_module(path.resolve()) for path in args.extra_module)
    prelude = helper_prelude(nodes)
    chunks.append(prelude)
    lane_certificate = ""
    if args.lane_certificate:
        if not args.lane_certificate_lemma.startswith(TARGET + "."):
            raise ValueError("Lane certificate lemma must live under the candidate helper namespace")
        lane_certificate = read_module(args.lane_certificate.resolve())
        chunks.append(lane_certificate)
    proof = helper_proof(template, args.lane_certificate_lemma if args.lane_certificate else None)
    helper_imports = ["BudgetRowSymmetry"] + [path.stem for path in args.extra_module]
    helper_imports += re.findall(r"^import\s+([^\n]+)$", lane_certificate, flags=re.M)
    helper = prelude + "\n" + strip_imports(lane_certificate) + "\n" + proof
    helper_path = HERE / "ConditionalHelper.lean"
    helper_path.write_text("\n".join("import " + name for name in dict.fromkeys(helper_imports)) + "\n\n" + helper)
    chunks.append(proof)
    if args.certificate:
        if not args.certificate_lemma.startswith(TARGET + "."):
            raise ValueError("Certificate lemma must live under the candidate helper namespace")
        chunks.append(read_module(args.certificate.resolve()))
        chunks.append(
            f"theorem {MAIN} : {template} :=\n"
            f"  {TARGET}.exact14_of_computation {args.certificate_lemma}\n"
        )
    if args.certificate:
        final_theorem = chunks.pop()
    else:
        final_theorem = ""
    candidate = (
        "import PEqualNP.Defs\n\nnamespace " + TARGET + "\n\n"
        + "\n".join(under_one_namespace(plain_module(c)) for c in chunks)
        + "\nend " + TARGET + "\n"
        + ("\n" + remap(final_theorem) if final_theorem else "")
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(candidate)
    report = compliance(candidate, row["imports"], bool(args.certificate))
    plain_read = subprocess.run(
        ["python", str(WORKSPACE / "pequalnp-proofs/tools/outside-read.py"), "--all", str(args.output)],
        capture_output=True, text=True,
    )
    report["official_plain_read"] = {"exit_code": plain_read.returncode, "output": plain_read.stdout + plain_read.stderr}
    report["static_checks_pass"] = report["static_checks_pass"] and plain_read.returncode == 0
    report.update({
        "candidate": str(args.output.resolve()), "candidate_sha256": digest(candidate.encode()),
        "sources": manifest,
        "conditional_helper": str(helper_path),
        "explicit_helper_hypotheses": (
            [] if args.lane_certificate else ["forall p in newLanes, SubRefuteN p.1 (p.2 - 1) 1"]
        ) + ["runNodeN true CELL_FULL 13 1 allLanes = true"],
        "remaining_numerical_obligations": [] if args.certificate else [
            *([] if args.lane_certificate else [
                {"mask": mask, "gate_bound_excluded": bound - 1, "not_budget": 1}
                for mask, bound in NEW_LANES
            ]),
            {"mask": 68719476735, "gate_bound_excluded": 13, "not_budget": 1},
        ],
        "lane_selection": {
            "path": str(args.lane_selection.resolve()),
            "sha256": digest(args.lane_selection.read_bytes()),
            "old_lane_count": len(nodes), "new_lanes": NEW_LANES,
            "total_lane_count": len(nodes) + len(NEW_LANES),
            "old_names": selection["names"],
        },
        "stripped_baseline_parts": ["section Wit", "old unrestricted exact13 final theorem"],
        "preserved_baseline_parts": ["generic search proofs", "167 checked submatrix nodes", "main_refute", "refute_core"],
        "assembly_only_transforms": ["remove all comments", "explicit gate-operation decidable equality", "single outer helper namespace"],
        "removed_obsolete_research_proofs": ["step_kidsN", "noptN_complete_core", "noptN_complete", "prove_submatN", "prove_nodeN"],
        "preserved_shared_research_declarations": ["liveTraceN_to_old", "kidsN", "stepN_eq", "SubRefuteN", "oneNotLower14_of_refute"],
    })
    if not report["static_checks_pass"]:
        (HERE / "assembly-report.json").write_text(json.dumps(report, indent=2))
        raise SystemExit(json.dumps(report, indent=2))
    if args.compile:
        start = time.monotonic()
        command = ["/home/agent/.elan/bin/lake", "env", "lean", "--root=" + str(args.output.parent.resolve()),
                   "-o", str(args.output.with_suffix(".olean").resolve()), str(args.output.resolve())]
        with (HERE / "candidate-build.log").open("w") as log:
            result = subprocess.run(command, cwd=REPO_LEAN, stdout=log, stderr=subprocess.STDOUT)
        report["compile"] = {"exit_code": result.returncode, "seconds": time.monotonic() - start}
    (HERE / "assembly-report.json").write_text(json.dumps(report, indent=2))
    print(json.dumps({k: report[k] for k in ["candidate", "utf8_bytes", "within_size_limit", "static_checks_pass", "mode"]}, indent=2))
    if args.compile:
        print(json.dumps(report["compile"], indent=2))
        raise SystemExit(report["compile"]["exit_code"])


if __name__ == "__main__":
    main()

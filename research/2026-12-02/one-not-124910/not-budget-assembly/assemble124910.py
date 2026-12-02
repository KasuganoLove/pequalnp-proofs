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
]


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


def helper_source(template: str, nodes: list[dict]) -> str:
    lanes = ",".join(f"({node['M']},{node['K'] + 1})" for node in nodes)
    checked = OLD_BASE + ".ball_nil"
    for node in reversed(nodes):
        checked = f"{OLD_BASE}.ball_cons {OLD_BASE}.{node['name']} ({checked})"
    return f"""namespace {TARGET}

def allLanes : List (Nat × Nat) := [{lanes}]

set_option maxRecDepth 100000 in
theorem allLanes_checked : ∀ p ∈ allLanes,
    {OLD_BASE}.SubRefute p.1 (p.2 - 1) :=
  {checked}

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

theorem exact14_of_computation
    (hBoolean : {OLD_COMPUTE}.runNodeN true {OLD_BASE}.CELL_FULL 13 1 allLanes = true) :
    {template} := by
  refine ⟨⟨upper14, upper14_fanin, upper14_earlier, upper14_notCount,
    upper14_size, upper14_rep⟩, ?_⟩
  intro C hF _hEarlier hNot hRep
  exact {OLD_SEARCH}.oneNotLower14_of_refute
    ({OLD_SEARCH}.prove_nodeN true allLanes_checked hBoolean) C hF hNot hRep

end {TARGET}
"""


def compliance(text: str, allowed_imports: list[str], has_final: bool) -> dict:
    code = code_without_comments(text)
    imports = re.findall(r"^import\s+([^\n]+)$", code, flags=re.M)
    options = re.findall(r"^set_option\s+(\S+)\s+([^\n]+)$", code, flags=re.M)
    namespaces = re.findall(r"^namespace\s+(\S+)\s*$", code, flags=re.M)
    forbidden = re.findall(
        r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern)\b|^\s*#\w+",
        code, flags=re.M,
    )
    non_scoped_options = [
        (name, value) for name, value in options
        if name not in {"maxRecDepth", "maxHeartbeats"} or not value.strip().endswith(" in")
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
        "non_scoped_or_unapproved_options": non_scoped_options,
        "option_count": len(options),
        "forbidden_tokens": forbidden,
        "string_literal_marker_present": '"' in code,
        "official_final_theorem_present": bool(re.search(r"^theorem " + re.escape(MAIN) + r"\s*:", code, re.M)),
        "mode": "certificate supplied" if has_final else "conditional helper only; no official final theorem",
    }
    result["static_checks_pass"] = all([
        result["within_size_limit"], not result["unapproved_imports"], not late_imports,
        not result["foreign_namespaces"], not non_scoped_options, not forbidden,
        not result["string_literal_marker_present"],
        result["official_final_theorem_present"] == has_final,
    ])
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "V_meta_124910__k14.lean")
    parser.add_argument("--extra-module", type=Path, action="append", default=[])
    parser.add_argument("--certificate", type=Path)
    parser.add_argument("--certificate-lemma", default=TARGET + ".computation_checked")
    parser.add_argument("--compile", action="store_true")
    args = parser.parse_args()
    row = json.loads((WORKSPACE / "pnp-dec2/lease-L-meta-124910.json").read_text())["gap"]
    template = row["template"].replace("@@VALUE@@", "14")
    all_nodes = json.loads((WORKSPACE / "pnp-dec2/not-budget-compute/nodes.json").read_text())
    nodes = [node for node in all_nodes if re.fullmatch(r"sub_\d+", node["name"])]
    assert [node["name"] for node in nodes] == [f"sub_{i}" for i in range(167)]
    manifest = []

    def read_module(path: Path) -> str:
        data = path.read_bytes()
        manifest.append({"path": str(path), "bytes": len(data), "sha256": digest(data)})
        return data.decode("utf-8")

    baseline = read_module(WORKSPACE / "dec2-V_meta_125422__k13.lean")
    cutoff = baseline.index("\nsection Wit\n")
    baseline = baseline[:cutoff] + f"\nend {OLD_BASE}\n"
    chunks = [baseline]
    chunks.extend(read_module(WORKSPACE / module) for module in MODULES)
    chunks.extend(read_module(path.resolve()) for path in args.extra_module)
    helper = helper_source(template, nodes)
    helper_path = HERE / "ConditionalHelper.lean"
    helper_path.write_text("import BudgetNode\n\n" + helper)
    chunks.append(helper)
    if args.certificate:
        if not args.certificate_lemma.startswith(TARGET + "."):
            raise ValueError("Certificate lemma must live under the candidate helper namespace")
        chunks.append(read_module(args.certificate.resolve()))
        chunks.append(
            f"theorem {MAIN} : {template} :=\n"
            f"  {TARGET}.exact14_of_computation {args.certificate_lemma}\n"
        )
    candidate = "import PEqualNP.Defs\n\n" + "\n".join(remap(strip_imports(c)) for c in chunks)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(candidate)
    report = compliance(candidate, row["imports"], bool(args.certificate))
    report.update({
        "candidate": str(args.output.resolve()), "candidate_sha256": digest(candidate.encode()),
        "sources": manifest,
        "conditional_helper": str(helper_path),
        "explicit_helper_hypothesis": "runNodeN true CELL_FULL 13 1 allLanes = true",
        "stripped_baseline_parts": ["section Wit", "old unrestricted exact13 final theorem"],
        "preserved_baseline_parts": ["generic search proofs", "167 checked submatrix nodes", "main_refute", "refute_core"],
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

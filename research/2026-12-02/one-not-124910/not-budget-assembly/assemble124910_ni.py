#!/usr/bin/env python3
"""Assemble the input-restricted root-projection route without changing snapshots.

Only actual baseline numeric dependencies are retained.  Without --certificate,
the result proves exact14 conditional on an explicit family of input refutations;
it does not introduce axioms or an official unconditional final theorem.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import re
import subprocess
import time
from pathlib import Path

import assemble124910 as shared
import compact_sources as compact


HERE = Path(__file__).resolve().parent
WORKSPACE = shared.WORKSPACE
DEFAULT_OUTPUT = HERE / "input-roots" / "V_meta_124910__k14.lean"
ROOT_PROJECTION = "PEqualNP.Research.RootProjection"
shared.MAPPINGS[ROOT_PROJECTION] = shared.TARGET + ".RootProjection"
shared.MAPPINGS["PEqualNP.Research.InputPermutation"] = shared.TARGET + ".InputPermutation"
shared.MAPPINGS["PEqualNP.Research.CriticalI2047"] = shared.TARGET + ".CriticalI2047"
shared.MAPPINGS["PEqualNP.Research.RestrictedI2007Col5"] = shared.TARGET + ".RestrictedI2007Col5"
shared.MAPPINGS["PEqualNP.Research.ScopedI2007Old137"] = shared.TARGET + ".ScopedI2007Old137"
shared.MAPPINGS["PEqualNP.Research.RestrictedI2007"] = shared.TARGET + ".RestrictedI2007"
for input_mask in [2047, 3543, 3927]:
    shared.MAPPINGS[f"PEqualNP.Research.RestrictedI{input_mask}"] = shared.TARGET + f".RestrictedI{input_mask}"
MODULES = [name for name in shared.MODULES if "RowSymmetry" not in name] + [
    "pnp-dec2/not-budget/" + name + ".lean" for name in [
        "BudgetInputDefs", "BudgetInputNode", "BudgetInputTransport",
        "BudgetRootObligations", "RootProjection", "InputRootProjection", "MainRootLists",
    ]
]
PLAIN_NAMES = {
    "prove_submatNI_root_obligations": "prove_submatNI_cases",
    "buildNI_refuted_of_root_obligations": "buildNI_refuted_of_cases",
    "buildN_refuted_of_root_obligations": "buildN_refuted_of_cases",
    "profile_root_wires": "profileWires",
    "ni_root_lanes_checked": "niRootLanesChecked",
}


def rendered_module(text: str) -> str:
    # The reader also rejects _root_ inside an ordinary identifier.  Use clear
    # local theorem names without that reserved namespace-escape substring.
    for old, new in PLAIN_NAMES.items():
        text = text.replace(old, new)
    return shared.under_one_namespace(compact.scope_limit_options(shared.plain_module(text)))


def minimal_module(path: Path, text: str) -> str:
    text = shared.minimal_research_module(path, text)
    if path.name == "BudgetLaneNode.lean":
        return text[:text.index("\ntheorem prove_submatNN ")] + text[text.index("\ntheorem buildN_to_old "):]
    if path.name == "BudgetRowSymmetry.lean":
        return text[:text.index("\ntheorem buildN_swapRows35 ")] + "\nend PEqualNP.Research.RowSymmetry\n"
    return text


def upper_prelude() -> str:
    old = shared.helper_prelude([])
    return "namespace " + shared.TARGET + "\n\n" + old[old.index("def upper14 "):]


def helper_proof(template: str, projection_certificates: bool = False) -> str:
    if projection_certificates:
        helper_name = "exact14_of_projection_certificates"
        binder = (f"(hValid : ∀ c ∈ {ROOT_PROJECTION}.mainProjectionCertificates,\n"
                  f"      {ROOT_PROJECTION}.ProjectionValid c)")
        refutation = f"{ROOT_PROJECTION}.main_refuted_of_projection_certificates hValid"
    else:
        helper_name = "exact14_of_input_refutations"
        binder = (f"(hInputs : ∀ I ∈ {ROOT_PROJECTION}.mainInputSets,\n"
                  f"      {ROOT_PROJECTION}.RefutesInputN I {shared.OLD_BASE}.CELL_FULL 13 1)")
        refutation = f"{ROOT_PROJECTION}.main_refuted_of_inputs hInputs"
    return f"""namespace {shared.TARGET}

theorem {helper_name}
    {binder} :
    {template} := by
  refine ⟨⟨upper14, upper14_fanin, upper14_earlier, upper14_notCount,
    upper14_size, upper14_rep⟩, ?_⟩
  intro C hF _hEarlier hNot hRep
  exact {shared.OLD_SEARCH}.oneNotLower14_of_refute
    ({refutation}) C hF hNot hRep

end {shared.TARGET}
"""


def read_pruner():
    path = WORKSPACE / "pnp-dec2/dependency-pruning/prune_baseline.py"
    spec = importlib.util.spec_from_file_location("prune_baseline_for_ni", path)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


def prune_baseline(text: str, seeds: set[str]) -> tuple[str, dict]:
    pruner = read_pruner()
    prefix, order, blocks = pruner.extract_blocks(text)
    dependencies = {
        name: set(re.findall(r"\bsub_\d+\b", block)) - {name}
        for name, block in blocks.items()
    }
    unknown = seeds - set(order)
    if unknown:
        raise ValueError("Unknown old numeric declarations: " + ", ".join(sorted(unknown)))
    closure: set[str] = set()

    def keep(name: str):
        if name in closure:
            return
        closure.add(name)
        for dep in dependencies[name]:
            keep(dep)

    for name in seeds:
        keep(name)
    names = [name for name in order if name in closure]
    result = prefix + "".join(blocks[name] for name in names)
    result += "\nend CircP\nend " + shared.OLD_BASE + "\n"
    return result, {
        "requested_seeds": sorted(seeds), "retained": names,
        "retained_numeric_count": len(names),
        "retained_numeric_bytes_before_remapping": sum(len(blocks[n].encode()) for n in names),
        "generic_prefix_bytes_before_remapping": len(prefix.encode()),
        "dropped": [name for name in order if name not in closure],
        "numeric_proofs_modified": False,
    }


def strip_legacy_search_proofs(text: str) -> tuple[str, dict]:
    """Remove old unrestricted proof bodies only when no old numeric lemma is used."""
    names = {
        "LaneInv", "laneInv_guard", "laneInv_binary_step", "laneInv_unary_step",
        "step_kidsL", "noptF_complete", "prove_submat", "prove_node",
    }
    lines = text.splitlines(keepends=True)
    declaration = re.compile(r"^(?:(?:private|protected)\s+)?(?:def|abbrev|theorem|lemma)\s+([^\s(:]+)")
    command = re.compile(r"^(?:(?:private|protected)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive|namespace|section|end|open|variable|set_option|attribute|noncomputable)\b")
    ranges = []
    found = set()
    for i,line in enumerate(lines):
        match = declaration.match(line)
        if not match or match[1] not in names:
            continue
        name = match[1]
        if name in found:
            raise ValueError("Duplicate old declaration: " + name)
        found.add(name)
        begin = i
        while begin and re.fullmatch(r"set_option \S+ \d+ in\n", lines[begin-1]):
            begin -= 1
        end = i+1
        while end < len(lines) and not command.match(lines[end]):
            end += 1
        ranges.append((begin,end,name))
    if found != names:
        raise ValueError("Old proof layout changed; missing " + repr(sorted(names-found)))
    removed = {name: len(''.join(lines[begin:end]).encode()) for begin,end,name in ranges}
    for begin,end,_ in reversed(ranges):
        del lines[begin:end]
    result = ''.join(lines)
    remaining = shared.code_without_comments(result)
    dangling = sorted(name for name in names if re.search(r"\b"+re.escape(name)+r"\b",remaining))
    if dangling:
        raise ValueError("Old search references remain after pruning: " + repr(dangling))
    return result, {"declarations": removed, "removed_bytes_before_remapping": sum(removed.values())}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--baseline-seed", action="append", default=[])
    parser.add_argument("--baseline-references", action="append", type=Path, default=[])
    parser.add_argument("--no-old-search-proofs", action="store_true",
                        help="For zero old numeric dependencies, drop the superseded unrestricted soundness chain")
    parser.add_argument("--extra-module", action="append", type=Path, default=[])
    parser.add_argument("--input-permutation", action="store_true",
                        help="Include generic budget-preserving input permutation transport")
    parser.add_argument("--projection-certificates", action="store_true",
                        help="Use the kernel-checked finite table of projection certificates")
    parser.add_argument("--map-namespace", action="append", default=[], metavar="OLD=SUFFIX",
                        help="Map an extra research namespace under the target helper namespace")
    parser.add_argument("--certificate", type=Path)
    parser.add_argument("--certificate-lemma")
    parser.add_argument("--compile", action="store_true")
    args = parser.parse_args()
    if args.certificate_lemma is None:
        args.certificate_lemma = shared.TARGET + (
            ".projection_certificates_checked" if args.projection_certificates else ".input_refutations_checked"
        )
    for mapping in args.map_namespace:
        old, sep, suffix = mapping.partition("=")
        if not sep or not old.startswith("PEqualNP.Research.") or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", suffix):
            parser.error("--map-namespace must be PEqualNP.Research.NAME=LocalSuffix")
        shared.MAPPINGS[old] = shared.TARGET + "." + suffix
    output = args.output.resolve()
    protected = {
        (HERE / "V_meta_124910__k14.lean").resolve(),
        (WORKSPACE / "dec2-V_meta_125422__k13.lean").resolve(),
        (WORKSPACE / "pnp-dec2/not-budget-compute/Baseline125422.lean").resolve(),
    }
    if output in protected:
        parser.error("Refusing to overwrite a verified source or candidate snapshot")
    if args.certificate and not args.certificate_lemma.startswith(shared.TARGET + "."):
        parser.error("Certificate lemma must live inside the target helper namespace")
    output.parent.mkdir(parents=True, exist_ok=True)
    row = json.loads((WORKSPACE / "pnp-dec2/lease-L-meta-124910.json").read_text())["gap"]
    template = row["template"].replace("@@VALUE@@", "14")
    manifest = []

    def read(path: Path) -> str:
        path = path.resolve()
        data = path.read_bytes()
        manifest.append({"path": str(path), "bytes": len(data), "sha256": shared.digest(data)})
        return data.decode()

    seeds = set(args.baseline_seed)
    seed_evidence = []
    for path in args.baseline_references:
        text = read(path)
        names = set(re.findall(r"\bsub_\d+\b", text))
        if re.search(r"\bmain_refute\b", text):
            names.add("main_refute")
        seeds.update(names)
        seed_evidence.append({"path": str(path.resolve()), "names": sorted(names)})
    baseline, dependency_report = prune_baseline(read(WORKSPACE / "dec2-V_meta_125422__k13.lean"), seeds)
    legacy_report = {"declarations": {}, "removed_bytes_before_remapping": 0}
    if args.no_old_search_proofs:
        if seeds:
            parser.error("--no-old-search-proofs requires zero old numeric seeds/references")
        baseline, legacy_report = strip_legacy_search_proofs(baseline)
    chunks = [("baseline", baseline)]
    for name in MODULES:
        path = WORKSPACE / name
        chunks.append((path.stem, minimal_module(path, read(path))))
    if args.input_permutation:
        for stem in ["BudgetRowSymmetry", "BudgetInputPermutation"]:
            path = WORKSPACE / "pnp-dec2/not-budget" / (stem + ".lean")
            chunks.append((stem, minimal_module(path, read(path))))
    if args.projection_certificates:
        for stem in ["ProjectionCertificates", "MainProjectionCertificates"]:
            path = WORKSPACE / "pnp-dec2/not-budget" / (stem + ".lean")
            chunks.append((stem, read(path)))
    for path in args.extra_module:
        chunks.append((path.stem, read(path)))
    prelude = upper_prelude()
    proof = helper_proof(template, args.projection_certificates)
    chunks += [("upper14", prelude), ("conditional_helper", proof)]
    final_theorem = ""
    if args.certificate:
        chunks.append(("input_certificate", read(args.certificate)))
        final_theorem = (
            f"\ntheorem {shared.MAIN} : {template} :=\n"
            f"  {shared.TARGET}.exact14_of_{'projection_certificates' if args.projection_certificates else 'input_refutations'} {args.certificate_lemma}\n"
        )
    rendered = [(name, rendered_module(body)) for name, body in chunks]
    candidate = (
        "import PEqualNP.Defs\n\nnamespace " + shared.TARGET + "\n\n"
        + "\n".join(body for _, body in rendered)
        + "\nend " + shared.TARGET + "\n"
        + shared.remap(final_theorem)
    )
    output.write_text(candidate)
    helper_path = output.parent / "ConditionalNIHelper.lean"
    helper_import = "MainProjectionCertificates" if args.projection_certificates else "MainRootLists"
    helper_path.write_text("import " + helper_import + "\nimport BudgetInputNode\n\n" + prelude + "\n" + proof)
    report = shared.compliance(candidate, row["imports"], bool(args.certificate))
    plain = subprocess.run(
        ["python", str(WORKSPACE / "pequalnp-proofs/tools/outside-read.py"), "--all", str(output)],
        capture_output=True, text=True,
    )
    report["official_plain_read"] = {"exit_code": plain.returncode, "output": plain.stdout + plain.stderr}
    report["static_checks_pass"] = report["static_checks_pass"] and plain.returncode == 0
    report.update({
        "route": "input-restricted root projection",
        "candidate": str(output), "candidate_sha256": shared.digest(candidate.encode()),
        "sources": manifest, "conditional_helper": str(helper_path),
        "explicit_helper_hypotheses": [
            "forall c in mainProjectionCertificates, ProjectionValid c" if args.projection_certificates
            else "forall I in mainInputSets, RefutesInputN I CELL_FULL 13 1",
        ],
        "official_final_has_open_hypotheses": False if args.certificate else None,
        "baseline_dependencies": dependency_report,
        "removed_legacy_search_proofs": legacy_report,
        "baseline_seed_evidence": seed_evidence,
        "component_bytes_after_remapping": {name: len(body.encode()) for name, body in rendered},
        "numerical_headroom_bytes": 512 * 1024 - len(candidate.encode()),
        "main_root_lane_count": 0,
        "preserved_research_wrappers": ["prove_submatNI", "prove_nodeNI", "buildN_refuted_of_root_obligations", "main_refuted_of_inputs"],
        "removed_duplicate_research_wrappers": ["step_kidsN", "noptN_complete_core", "noptN_complete", "prove_submatN", "prove_nodeN", "prove_submatNN", "prove_nodeNN"],
        "preserved_old_budget_bridges": ["SubRefuteN", "oneNotLower14_of_refute", "buildN_to_old", "SubRefuteN_of_SubRefute"],
        "numeric_obligations_asserted_as_axioms": False,
        "ordinary_identifier_renames": PLAIN_NAMES,
    })
    report_path = output.with_suffix(".assembly.json")
    if not report["static_checks_pass"]:
        report_path.write_text(json.dumps(report, indent=2))
        raise SystemExit(json.dumps({k: v for k, v in report.items() if k not in {"sources", "namespace_roots", "baseline_dependencies"}}, indent=2))
    if args.compile:
        start = time.monotonic()
        command = ["/home/agent/.elan/bin/lake", "env", "lean", "--root=" + str(output.parent),
                   "-o", str(output.with_suffix(".olean")), str(output)]
        with output.with_suffix(".build.log").open("w") as log:
            result = subprocess.run(command, cwd=shared.REPO_LEAN, stdout=log, stderr=subprocess.STDOUT)
        report["compile"] = {"exit_code": result.returncode, "seconds": time.monotonic() - start}
    report_path.write_text(json.dumps(report, indent=2))
    print(json.dumps({k: report[k] for k in ["candidate", "utf8_bytes", "numerical_headroom_bytes", "static_checks_pass", "mode"]}, indent=2))
    if args.compile:
        print(json.dumps(report["compile"], indent=2))
        raise SystemExit(report["compile"]["exit_code"])


if __name__ == "__main__":
    main()

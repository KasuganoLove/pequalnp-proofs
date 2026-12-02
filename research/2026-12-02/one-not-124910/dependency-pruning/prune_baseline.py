#!/usr/bin/env python3
"""Retain a transitive subset of checked numeric lemmas without changing proofs.

The generic baseline prefix is preserved byte for byte.  The default seed set
is empty: main K=13 roots do not need numeric lanes.  Add only old sub_i lemmas
that are actually used by the input-restricted subcertificates.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[1]
SOURCE = WORKSPACE / "dec2-V_meta_125422__k13.lean"
REPO_LEAN = WORKSPACE / "pequalnp-proofs/lean"
OLD_NAMESPACE = "PEqualNP.Outside.V_meta_125422__k13_aux"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def extract_blocks(text: str) -> tuple[str, list[str], dict[str, str]]:
    lines = text.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    starts = []
    for idx, line in enumerate(lines):
        match = re.match(r"^lemma (sub_\d+|main_refute)\b", line)
        if not match:
            continue
        beginning = idx
        while beginning and re.fullmatch(r"set_option \S+ \d+ in\n", lines[beginning - 1]):
            beginning -= 1
        starts.append((match.group(1), offsets[beginning]))
    expected = [f"sub_{idx}" for idx in range(167)] + ["main_refute"]
    assert [name for name, _ in starts] == expected, "Unexpected numeric declaration layout"
    tail = text.index("\ntheorem refute_core", starts[-1][1]) + 1
    blocks = {}
    for idx, (name, beginning) in enumerate(starts):
        end = starts[idx + 1][1] if idx + 1 < len(starts) else tail
        blocks[name] = text[beginning:end]
    prefix = text[:starts[0][1]]
    stack = []
    for line in prefix.splitlines():
        opened = re.fullmatch(r"(namespace|section) (\S+)", line)
        closed = re.fullmatch(r"end (\S+)", line)
        if opened:
            stack.append(opened.group(2))
        elif closed:
            assert stack and stack.pop() == closed.group(1), "Unexpected scope nesting"
    assert stack == [OLD_NAMESPACE, "CircP"], stack
    return prefix, expected, blocks


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--seed", action="append", default=[])
    parser.add_argument("--references", type=Path, action="append", default=[])
    parser.add_argument("--lanes-json", type=Path, action="append", default=[])
    parser.add_argument("--allow-external-lanes", action="store_true")
    parser.add_argument("--compile", action="store_true")
    args = parser.parse_args()
    source_path = args.source.resolve()
    output = args.output.resolve()
    forbidden = {
        source_path,
        WORKSPACE / "pnp-dec2/not-budget-compute/Baseline125422.lean",
        WORKSPACE / "pnp-dec2/not-budget-assembly/V_meta_124910__k14.lean",
    }
    if output in forbidden:
        raise SystemExit("Refusing to overwrite a verified source or assembled candidate")
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode("utf-8")
    prefix, order, blocks = extract_blocks(source)
    dependencies = {
        name: sorted(set(re.findall(r"\bsub_\d+\b", block)) - {name},
                     key=lambda token: int(token[4:]))
        for name, block in blocks.items()
    }
    for name, deps in dependencies.items():
        assert all(dep in blocks for dep in deps), (name, deps)
        assert all(order.index(dep) < order.index(name) for dep in deps), name
    numeric_by_lane = {}
    for name in order[:-1]:
        match = re.search(r"lemma " + name + r" : SubRefute (\d+) (\d+) :=", blocks[name])
        assert match, name
        mask, excluded = map(int, match.groups())
        numeric_by_lane.setdefault((mask, excluded + 1), []).append(name)

    seeds = set(args.seed)
    seed_evidence = [{"kind": "explicit", "names": sorted(seeds)}]
    for path in args.references:
        data = path.read_bytes()
        names = set(re.findall(r"\bsub_\d+\b", data.decode("utf-8")))
        if re.search(r"\bmain_refute\b", data.decode("utf-8")):
            names.add("main_refute")
        seeds.update(names)
        seed_evidence.append({"kind": "lean_reference", "path": str(path.resolve()),
                              "sha256": sha(data), "names": sorted(names)})

    external_lanes = []
    for path in args.lanes_json:
        data = path.read_bytes()
        names = set()

        def visit(value: object) -> None:
            if isinstance(value, dict):
                for name in value.get("names", []):
                    if isinstance(name, str) and re.fullmatch(r"sub_\d+", name):
                        names.add(name)
                lanes = value.get("lanes", [])
                if isinstance(lanes, list):
                    for lane in lanes:
                        if not (isinstance(lane, list) and len(lane) == 2
                                and all(isinstance(x, int) for x in lane)):
                            continue
                        matches = numeric_by_lane.get(tuple(lane), [])
                        if matches:
                            names.add(matches[0])
                        else:
                            external_lanes.append({"path": str(path.resolve()), "lane": lane})
                for key, child in value.items():
                    if key not in {"lanes", "names"}:
                        visit(child)
            elif isinstance(value, list):
                for child in value:
                    visit(child)

        visit(json.loads(data))
        seeds.update(names)
        seed_evidence.append({"kind": "lane_json", "path": str(path.resolve()),
                              "sha256": sha(data), "names": sorted(names)})
    if external_lanes and not args.allow_external_lanes:
        raise SystemExit("Some lanes need separate certificates; supply --allow-external-lanes "
                         "only when those proofs are assembled separately:\n" + json.dumps(external_lanes))
    unknown = seeds - set(order)
    if unknown:
        raise SystemExit("Unknown numeric declaration(s): " + ", ".join(sorted(unknown)))
    closure = set()

    def retain(name: str) -> None:
        if name in closure:
            return
        closure.add(name)
        for dep in dependencies[name]:
            retain(dep)

    for name in seeds:
        retain(name)
    kept = [name for name in order if name in closure]
    dropped = [name for name in order if name not in closure]
    result = prefix + "".join(blocks[name] for name in kept)
    result += "\nend CircP\nend " + OLD_NAMESPACE + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(result)
    report = {
        "source": str(source_path), "source_sha256": sha(source_bytes),
        "output": str(output), "output_sha256": sha(result.encode()),
        "utf8_bytes": len(result.encode()), "generic_prefix_bytes": len(prefix.encode()),
        "retained_numeric_bytes": sum(len(blocks[name].encode()) for name in kept),
        "retained_numeric_count": len(kept), "retained": kept, "removed": dropped,
        "seeds": sorted(seeds), "seed_evidence": seed_evidence,
        "dependencies": dependencies, "external_lanes": external_lanes,
        "removed_non_numeric_tail": ["refute_core", "section Wit", "old final exact13 theorem"],
        "numeric_proofs_modified": False,
    }
    report_path = output.with_suffix(".report.json")
    if args.compile:
        start = time.monotonic()
        command = ["/home/agent/.elan/bin/lake", "env", "lean",
                   "--root=" + str(output.parent), "-o", str(output.with_suffix(".olean")), str(output)]
        with output.with_suffix(".build.log").open("w") as log:
            compiled = subprocess.run(command, cwd=REPO_LEAN, stdout=log, stderr=subprocess.STDOUT)
        report["compile"] = {"exit_code": compiled.returncode, "seconds": time.monotonic() - start}
    report_path.write_text(json.dumps(report, indent=2))
    print(json.dumps({key: report[key] for key in ["output", "utf8_bytes", "retained_numeric_count", "seeds"]}, indent=2))
    if args.compile:
        print(json.dumps(report["compile"], indent=2))
        raise SystemExit(report["compile"]["exit_code"])


if __name__ == "__main__":
    main()

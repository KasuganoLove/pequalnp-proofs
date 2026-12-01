# Finite-circuit research certificates — 2026-12-01

This directory preserves seven circuits found during CPU synthesis and their
Lean kernel-checked certificates. Each associated official task asks for a
circuit with **at most ten gates**. The circuits here use **eleven or twelve
gates**, so these files do not prove those official tasks. No minimality, lower
bound, or new upstream contribution is claimed.

| Associated task | 5×5 matrix mask | Actual gates | Official bound |
| --- | ---: | ---: | ---: |
| L-meta-19527 | 3187468 | 11 | 10 |
| L-meta-19679 | 11700309 | 11 | 10 |
| L-meta-19703 | 7865809 | 11 | 10 |
| L-meta-19517 | 7876468 | 12 | 10 |
| L-meta-19519 | 3675834 | 12 | 10 |
| L-meta-19524 | 12063829 | 12 | 10 |
| L-meta-19673 | 3249493 | 12 | 10 |

## What is certified

`CircuitResearch.lean` defines each literal gate list in the namespace
`PEqualNP.Research.CircuitResearch` and proves four statements for each circuit:

- `FanInTwo`: the allowed gate types and fan-in bound.
- `NestedCover.ReadsBack 10`: every gate reads only a primary input or an
  earlier gate. Here `10` counts the five row and five column input wires;
  it is not a gate-count bound.
- `size`: equality to the actual eleven- or twelve-gate count above.
- `Represents`: exact agreement with the indicated mask on every one-row,
  one-column input pair.

The imported definitions are `PEqualNP.Defs.Represents` and
`PEqualNP.Defs.NestedCoverCircuit`. Matrix bit `5 * i + j` encodes entry `(i, j)`.
Input wires `0..4` are the row one-hot bits, input wires `5..9` are the column
one-hot bits, and gate index `j` produces wire `10 + j`.

All 28 theorems compiled with the repository's Lean 4.36.0 environment. The
finite claims use `decide +kernel`; the file contains no `sorry` or
`native_decide`. The separate `CircuitResearchAxioms.lean` diagnostic imports
the compiled module and prints all theorem dependencies. Its recorded output
in `CircuitResearch-axioms.log` lists:

- `size`: no axioms;
- `readsBack` and `represents`: `propext`;
- `fanInTwo`: `propext`, `Classical.choice`, and `Quot.sound`.

There are no `sorryAx` dependencies. Compilation and axiom-diagnostic exit
codes are stored beside their logs. `CircuitResearch-verification.json`
records the source hash, masks, counts, and diagnostic results.

## Recompile the Lean certificates

Run the following from the repository's `lean` directory after preparing its
pinned dependencies and compiled `PEqualNP.Defs` modules:

```bash
circuits_dir="$(cd ../research/2026-12-01/continuation/circuits && pwd)"
LAKE_ARTIFACT_CACHE=false lake env lean \
  --root="$circuits_dir" \
  -o "$circuits_dir/CircuitResearch.olean" \
  "$circuits_dir/CircuitResearch.lean"

LAKE_ARTIFACT_CACHE=false lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  exec lean --root="$1" "$1/CircuitResearchAxioms.lean"
' _ "$circuits_dir"
```

The `--root` argument is required because these research sources are outside
the `lean` directory. The generated `.olean` is a local build artifact and is
not included in this directory's preserved source files.

## Independently check the concrete witnesses

`witnesses.json` contains all seven literal circuits and the names and SHA-256
digests of the original search output artifacts. Those original scratch
artifacts are not required to use this package.

The following command requires only Python's standard library:

```bash
python3 research/2026-12-01/continuation/circuits/verify_witnesses.py
```

Run it from the repository root, or invoke the script by its full path from
any directory. It checks gate arities, backward references, output bounds,
actual counts, all **175** promised input pairs, and agreement between the
JSON gate lists and Lean definitions. The saved result is
`scalar-verification.json`. This is a reproducible scalar evaluation in
addition to the Lean proofs; it does not establish a lower bound.

## Search sources

The portable source copies retain the exploratory encodings used in this
session. They contain no dependency directory or executable binary.

- `synth.py`: Z3 bit-vector synthesis with AND/OR and optional NOT gates.
- `cnf_synth.py`: a Boolean CNF encoding solved through Z3's SAT tactic, with
  optional exact NOT count and excluded primary input indices.
- `cgp.cpp`: heuristic Cartesian genetic programming search, including an
  optional initial gate-list text file.

Install `z3-solver` in a normal Python environment to use the Python search
scripts. They use a standard `import z3` and do not inject a local package path.
The session's searches used Z3 5.4.1.0. For example, from this directory:

```bash
python3 synth.py 5 5 3187468 10 --not --timeout-ms 180000 --seed 1
python3 cnf_synth.py 5 5 3187468 10 --not-count 1 --timeout-ms 180000 --seed 1
g++ -O3 -std=c++17 cgp.cpp -o /tmp/pnp-cgp
/tmp/pnp-cgp 5 5 3187468 10 3 90 1
```

The C++ arguments are `rows columns mask desired_gate_bound operation_count
seconds seed [initial_gate_file]`; `operation_count` is `2` for AND/OR or `3`
for AND/OR/NOT. Its 64-bit representation is intended for positive matrix
dimensions with fewer than 64 cells, as in these 5×5 searches. An optional
initial gate file starts with its gate count, followed by `op a b` lines;
operation codes are `0 = AND`, `1 = OR`, `2 = NOT`. For NOT, repeat its operand
in both slots. Inputs must refer to existing earlier wires, and the seed
must fit the internal gate capacity `min(60, max(24, 3 * desired_gate_bound))`.

These are exploratory tools, not formal lower-bound certificates. Their
constraints exclude some syntactic circuits, and timeout/`unknown` or a
heuristic failure does not prove impossibility. A successful returned witness
must be checked against the precise official statement before submission.
The supplied seven witnesses are the larger valid circuits actually found;
no successful ten-gate search is represented here.

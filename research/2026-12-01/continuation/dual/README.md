# Two-output circuit for mask 862

`DualCircuitResearch.lean` certifies the actual **16-gate** AND/OR circuit in
`clb167-cgp.json`. On all 16 inputs containing exactly one true row wire and
one true column wire, output 22 computes mask 862 and output 23 computes its
complement, 64673. The circuit has four row inputs followed by four column
inputs. Gate `j` produces wire `8 + j`.

The official task **L-clb-167 requires at most 15 gates**. This construction
does not prove that task. Six Lean theorems certify `Monotone2`, `ReadsBack 8`,
the exact size, valid output indices, and both `Represents` claims. The
independent axiom diagnostic is kept separate from the proof source.

## Reproduce the proof

From the repository's `lean` directory, with its pinned environment ready:

```bash
dual_dir="$(cd ../research/2026-12-01/continuation/dual && pwd)"
LAKE_ARTIFACT_CACHE=false lake env lean \
  --root="$dual_dir" -o "$dual_dir/DualCircuitResearch.olean" \
  "$dual_dir/DualCircuitResearch.lean"
LAKE_ARTIFACT_CACHE=false lake env bash -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  exec lean --root="$1" "$1/DualCircuitAxioms.lean"
' _ "$dual_dir"
```

The checked source hash and exit codes are recorded in `verification.json`.
Generated `.olean` files are not preserved in this source checkpoint.

## Search and local analysis

`clb167-audit.json` records all 16 scalar evaluations, wire truth tables,
reachability, the exact promise-dependent simplification, and the limits of
the finite semantic rewrite searches. Deleting up to three old intermediate
functions and introducing up to two functions from the described finite
pool did not yield a 15-gate circuit. This is not a global lower bound.

`dual_synth.py` is the restricted bit-vector search used for masks 311 and
362. Their saved `unknown` results mean timeout, not unsatisfiability. It
requires the `z3-solver` Python package. `dual_cgp_seeded.cpp` is the heuristic
search used for mask 862, including an optional input seed. For example:

```bash
g++ -O3 -std=c++17 dual_cgp_seeded.cpp -o /tmp/pnp-dual-cgp
/tmp/pnp-dual-cgp 862 15 120 840 clb167-seed.txt
```

Its arguments are `mask desired_bound seconds random_seed [seed_file]`.
The seed file begins with a gate count, followed by `a b op` lines with
`op=0` for AND and `op=1` for OR. Both promise outputs are located by their
truth tables. A zero-error result can still exceed the required gate bound;
the saved seeded run found 16 gates again.

The separate `clb167_local_rewrite.cpp` reproduces the bounded semantic
rewrite search. Neither source is a formal lower-bound certificate. A
successful smaller gate list would require independent evaluation and Lean
verification before any official submission.

`fixed_cone_synth.py` checks one further local construction: fix the nine-gate
negative-output cone from `clb167-audit.json`, then add at most six binary AO
gates for the positive output. Separate CNF and bit-vector encodings both
returned `unsat`. They allow repeated operands and redundant gates, so a
shorter extension can be padded. These solver results only concern that
fixed cone, are not Lean lower-bound proofs, and do not exclude a different
15-gate joint circuit. The script imports the small CNF helper from the
sibling `circuits/` directory and otherwise needs only `z3-solver`.

```bash
python3 fixed_cone_synth.py cnf --seed 1 --timeout-ms 60000 --output /tmp/clb167-cnf.json
python3 fixed_cone_synth.py bv --seed 2 --timeout-ms 60000 --output /tmp/clb167-bv.json
```

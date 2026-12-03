# Circuit bounds for table 7587890868

On the promise that exactly one of six row indicators and one of six column indicators is active, every fan-in-two AND/OR/NOT circuit representing this table has at least 13 gates. A size-13 circuit must leave one of the following pairs of indicators unread, using zero-based row and column indices: (2,3), (4,3), or (4,5). A public 16-gate monotone witness supplies the current upper bound. The desk asks for the exact minimum of the unrestricted model. [Official 16-gate witness](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_81108.lean)

`Support349.lean` proves both conclusions by restricting to one of five copies of the four-by-four table 5805. The restrictions reuse the variable-removal accounting proved by Gan-Tu and the 10-gate minor bound proved by wtho704. The Lean kernel independently replayed the two conclusions. [Restriction proof](https://github.com/open-goat/pequalnp-proofs/pull/141617) · [Minor bound](https://github.com/open-goat/pequalnp-proofs/pull/134912)

`SevenInput349.lean` shows that a 13-gate solution would induce a 10-gate realization of 5805 with the fourth row encoded by three false indicators. `SevenWitness349.lean` proves that this restricted minimum is exactly 10, including an explicit witness. This subproblem leaves all three possible support patterns open.

## Reproduction

With the upstream Lean 4.36.0 dependencies and `PEqualNP.Defs` built, run these commands from the repository root. The extractor verifies the registered source hashes before preparing the two dependencies.

```bash
research="$PWD/research/table-125349"
build="$PWD/lean/.lake/build/research-125349"
python3 "$research/assemble-support.py" lean/PEqualNP/Outside "$build"
cp "$research/"*.lean "$build/"
cd lean
lake env bash -c '
  set -eu
  build="$1"
  export LEAN_PATH="$build:$LEAN_PATH"
  for module in RegisteredRestriction349 Registered5805 Support349 SevenInput349 SevenWitness349
  do
    lean -j1 -D Elab.async=false -R "$build" -o "$build/$module.olean" "$build/$module.lean"
  done
' _ "$build"
```

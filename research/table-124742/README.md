# Gate bounds for table 4106408566

`Table124742.lower` applies to every circuit using fan-in-two AND, OR and NOT gates that computes the row-major mask on one active row and one active column. It allows any number of NOT gates and any output wire. The official one-NOT value task inherits the bound. A registered monotone circuit gives an upper bound of 15. [15-gate witness](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/V_meta_124179__k15.lean)

All six row patterns differ, and all six column patterns differ. Consequently, no two indicators on one shore can both be absent from the output dependency support. Setting indicators to false and restricting to the remaining one-hot cells saves at least one gate per distinct deleted indicator in that support. [Gan-Tu's restriction theorem](https://github.com/open-goat/pequalnp-proofs/pull/141617)

In row order `[0,2,5,3]` and column order `[4,0,1,2]`, the retained 4×4 table has mask 5805 and requires at least ten gates. A hypothetical circuit with at most twelve gates can therefore use at most two of the deleted indicators R1, R4, C3, C5. At least one on each shore is used, so each shore omits one indicator from that list. In particular, R2 and C4 are both used. [wtho704's 5805 lower bound](https://github.com/open-goat/pequalnp-proofs/pull/134912)

Deleting R2 and C4 saves two gates. In row order `[0,4,3,5,1]` and column order `[2,3,1,0,5]`, the resulting table is the 25-bit complement of 22658506. The restricted circuit would have at most ten gates. Adding one NOT at its output would compute 22658506 with eleven, contradicting its registered 12-gate lower bound. [Registered 5×5 proof](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/V_meta_123972__k12.lean)


The separate 15-gate witness in `Interval.lean` uses exactly one NOT. Its 11-gate precursor has just two incorrect cells. It misses row 5, column 0 and accepts row 2, column 4. A shared correction drawn from the two row and column indicators fixes both. The file verifies the corrected circuit on all 36 inputs. The source for the starting five-by-five circuit is the registered proof for L-meta-123990. The exact value with at most one NOT remains in the interval 13–15.

## Reproduction

From the repository root, with its pinned Lean and Mathlib dependencies built, run the commands below. The extractor verifies the source hashes of the restriction and 5805 dependencies.

```bash
research="$PWD/research/table-124742"
build="$PWD/lean/.lake/build/table-124742"
mkdir -p "$build"
python3 "$research/assemble-support.py" lean/PEqualNP/Outside "$build"
cp lean/PEqualNP/Outside/V_meta_123972__k12.lean "$build/"
cp "$research/"*.lean "$build/"
cd lean
lake env bash -c '
  set -eu
  build="$1"
  export LEAN_PATH="$build:$LEAN_PATH"
  for m in RegisteredRestriction349 Registered5805 V_meta_123972__k12 Refund Lower13 Interval
  do
    lean -j1 -D Elab.async=false -R "$build" -o "$build/$m.olean" "$build/$m.lean"
  done
' _ "$build"
```

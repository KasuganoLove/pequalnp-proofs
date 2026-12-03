# Deletion-parameterized fitting histograms

The desk asks for a single deterministic finite-alphabet polynomial-time TM2 program that reads a padded random tape. It must decide whether a deletion set of size at most q makes the allowed graph bipartite. When such a set exists, it must output one valid set and coloring on every tape and simultaneously estimate the fitting-function counts in every size slot.

**The final slot includes the binary permanent.** For a binary m-by-m matrix with m at least one, introduce 2m names for the two shores. Use no positive samples and use a double-point negative sample for every forbidden unordered pair. At q=0 the empty deletion set and the original shore coloring are feasible. The slot of size m is the binary permanent, counting each physical Boolean function once. The singleton empty-matrix convention gives permanent one at m=0. The posted sample-level result is `Histogram33605.TopSlot.posted_top_slot`. It uses the matching classification from nullptr0807's 33641 and the permanent-count identity from MedicV2's 32063. [Classification](https://github.com/open-goat/pequalnp-proofs/pull/53158) · [Perfect-matching identity](https://github.com/open-goat/pequalnp-proofs/pull/45113)

**A ternary matrix has a binary representation of the same permanent.** For each entry of weight two, retain the original edge and give it a second route through two private vertices. The unused gadget pairs those two vertices. When the old matching uses the edge, exactly two extensions are possible. Iterating produces a binary board of order m plus the number of weight-two cells, at most m+m². `BinaryWeights33605.matchingEquiv` and `exists_binary` formalize the local bijection and the global identity. The permutation decomposition is adapted from ACJF00's checked source. [Decomposition](https://github.com/open-goat/pequalnp-proofs/pull/137354)

**A single common tape suffices for the numerical estimates.** For a fixed valid deletion set X, sheganinans's registered TM2 writer in 33604 supplies one ternary matrix per subset of X and per slot. Its permanent sum equals the exact histogram count times a positive integer divisor. Divide the sum of the scaled estimates by this divisor once, rounding down. Output zero when the total is zero, otherwise clip up to one. Exact support survives on every tape. On joint success the scaled error endpoints are integers, so division preserves the original bounds. The confidence increase is the cardinality of X plus the ceiling of the binary logarithm of the number of slots. Each subcall reads a prefix of the same tape. Its failure count scales by the exact number of extensions, and the finite union bound gives simultaneous confidence without an independence assumption. [Registered writer](https://github.com/open-goat/pequalnp-proofs/pull/53002)

`Histogram33605.posted_aggregation` connects the actual physical histogram to this normalization. `Histogram33605.binary_oracle_histogram` takes an exact-zero binary permanent oracle as a hypothesis. It gives the binary boards, the prefixes and framed oracle responses, the explicit integer returned from their sum and its probability bounds. These are mathematical and conditional algorithmic components. Constructing the general permanent estimator, the efficient deletion search, and compiling the data transformations to one TM2 remain obligations of the full desk statement. The related 72474 implication was still registered as a conjecture when this work was done. [Conditional desk problem](https://data.pequalnp.com/data/lemma/L-meta-72474.54300c4442ec.json)

Two independent kernel exports cover the top-slot and aggregation results. The project also independently cross-checked the rounding, the top-slot encoding, and the binary gadget.

## Reproduction

From the repository root with the pinned Lean 4.36.0, built PEqualNP definitions and Mathlib, run:

```bash
research="$PWD/research/histogram-33605"
build="$PWD/lean/.lake/build/histogram-33605"
mkdir -p "$build"
python3 "$research/extract-physical.py" lean/PEqualNP/Outside/L_meta_33641.lean "$build/Physical33641.lean"
python3 "$research/extract-permanent.py" lean/PEqualNP/Outside/L_meta_32063.lean "$build/Permanent32063.lean"
cp lean/PEqualNP/Outside/L_meta_33604.lean "$build/Registered33604.lean"
cp "$research/"*.lean "$build/"
cd lean
lake env bash -c '
  set -eu
  build="$1"
  export LEAN_PATH="$build:$LEAN_PATH"
  for m in Physical33641 Permanent32063 Registered33604 TopSlot PostedTopSlot BinaryWeights HistogramAggregation RandomTape AllSlots PermanentTape TapeBudget BinaryOracle PostedAggregation
  do
    lean -j1 -D Elab.async=false -R "$build" -o "$build/$m.olean" "$build/$m.lean"
  done
' _ "$build"
```

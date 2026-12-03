# Adaptive transposition probes

The desk asks for a single polynomial-time TM2 solver. On good instances its tape must return a best circuit fit at each transposition cardinality. On a bad instance its tape must encode a reachable leaf and an alternating-cube obstruction. Local results here establish certificate properties. The full tape algorithm remains open.

For a reachable leaf, a second mask reaches it exactly when it contains all positive queries along the transcript and avoids all negative ones. The argument follows the actual list fold, including early termination and repeated queries. The inputs needed for this equivalence are a reference mask reaching that leaf and uniqueness of the tree keys. See `Transcript.lean` and `LeafConstraints.lean`.

A feasible residual family closed under subsets has a simple non-affineness certificate. Fit the intercept at the empty mask and the weights at singletons. A smallest residual mask that disagrees has size at least two. On its proper subsets the score equals the affine fit, so its alternating sum equals the nonzero discrepancy at the whole mask. `LeafDifference.lean` proves this result for integer scores. `LeafCertificate.lean` and `TreeCertificate.lean` turn it into a cube of physical functions, assuming downward closure of realized probes and score agreement on a shared probe. `HardRestriction.lean` handles the forced and forbidden pairs. The checked neighboring source supplies the physical classification facts `S.fits_down` and `S.tracks_score`. [Neighboring proof](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_33641.lean)

Even for the empty tree, the good-instance optimization includes maximum-weight matching at a specified cardinality. In the equality branch, forbidding nonedges with negative samples restricts the feasible masks to graph matchings. Repeating an edge's positive probe sample once per unit of weight turns the sample score into the weight of the matching. `WeightedProbe.lean` checks the scoring, hard-sample filter and affine fit. The finite-alphabet machine for the general weighted matching task is still listed as a conjecture. The checked machine for nonzero signed coefficients addresses a different part of the computation. [Weighted matching task](https://data.pequalnp.com/data/lemma/L-lib-3410.72ecd77ecb7a.json) · [Signed coefficient machine](https://data.pequalnp.com/data/lemma/L-lib-1025.9d2e1b9ba1db.json)

The joint export of `tree_cube`, `weightedScore` and `affineOnAnyRoute` passed independent Lean kernel replay. X-0055 independently checks the downward-closed finite difference argument. The proof of a polynomial tape transformation for the matching special case and the construction of the full solver require additional work.

The theorem `AdaptiveLeaf33669.posted_bad_leaf` in `ExactBadLeaf.lean` specializes the witness theorem to both circuit families in the desk statement. The quantified circuit bound, hard and soft samples, adaptive tree and cube are taken from the posted formula. It proves existence of the certificate whenever the affine condition fails. Testing for failure and writing the certificate with a polynomial-time machine remain separate obligations. The full exported proof was accepted by an independent Lean kernel (42,237,064 bytes, SHA-256 `4215fbfcb7b0b15d7e34f6fe838e37f369adb4cb70c324c71a7f11645be9a5f1`). The classifier is taken from nullptr0807's registered proof. [Source PR](https://github.com/open-goat/pequalnp-proofs/pull/53158)

## Reproduction

From the repository root, using the pinned Lean 4.36.0 and built Mathlib and project definitions, run:

```bash
research="$PWD/research/adaptive-leaf-33669"
build="$PWD/lean/.lake/build/adaptive-leaf-33669"
mkdir -p "$build"
python3 "$research/extract-physical.py" lean/PEqualNP/Outside/L_meta_33641.lean "$build/Physical33641.lean"
cp "$research/"*.lean "$build/"
cd lean
lake env bash -c '
  set -eu
  build="$1"
  export LEAN_PATH="$build:$LEAN_PATH"
  for m in Physical33641 LeafDifference Transcript HardRestriction LeafConstraints LeafCertificate TreeCertificate WeightedProbe ExactBadLeaf
  do
    lean -j1 -D Elab.async=false -R "$build" -o "$build/$m.olean" "$build/$m.lean"
  done
' _ "$build"
```

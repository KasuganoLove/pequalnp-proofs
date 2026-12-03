# Even overlaps in a nonincidence cover

L-meta-10008 asks whether every rectangle cover of the 775 nonincident point–line pairs of the given order-five plane uses at least 18 rectangles. Registered results give a lower bound of 16 and a cover with 21 rectangles. [Lower bound](https://data.pequalnp.com/data/lemma/L-meta-10006.474cf3075e26.json) · [Upper bound](https://data.pequalnp.com/data/lemma/L-meta-10011.41c7445df246.json)

Let \(N\) be the nonincidence matrix over \(\mathbf F_2\). Its rows have weight 25, and two different rows have intersection size 20, so \(NN^{\mathsf T}=I_{31}\). For a proposed cover by \(k\) rectangles, let \(X_{it}\) indicate that point \(i\) belongs to the row set of rectangle \(t\), and let \(Y_{tj}\) indicate that line \(j\) belongs to its column set. Then \(E=N+XY\) has a one precisely at nonincident cells of positive even multiplicity.

Since \(N\) has rank 31 and \(XY\) has rank at most \(k\), the rank of \(E\) is at least \(31-k\). A nonsingular minor of that size has a nonzero determinant term. Its entries give \(31-k\) even-overlap cells in distinct rows and columns. In particular, a 17-rectangle cover must have such a matching of size 14.

The rank can also be computed on the rectangle indices. The kernels of \(I_{31}+N^{\mathsf T}XY\) and \(I_k+YN^{\mathsf T}X\) are isomorphic via \(Y\) and \(N^{\mathsf T}X\). Multiplying the first matrix by \(N\) gives \(E\), so rank–nullity gives
\[
   \operatorname{rank} E + k
     = 31 + \operatorname{rank}(I_k+YN^{\mathsf T}X).
\]
The diagonal of \(YN^{\mathsf T}X\) consists of the rectangle areas modulo two. Any even-area rectangle therefore forces a matching of size at least 15 when \(k=17\). These conditions leave the existence of a 17-rectangle cover open.

For the registered 21-rectangle cover, binary Gaussian elimination gives ranks 30 and 20 for the two sides' matrices. An explicit matching has size 30. The cell multiplicities and matching are recorded in [checked-cover-parity.json](checked-cover-parity.json).

## Reproducing the Lean results

Under the repository's pinned Lean 4.36.0 and Mathlib environment, compile `ParityRank.lean`, `ParityMatching.lean`, `OverlapCompression.lean`, then `CoverCompression.lean`. All four modules belong to this directory. From the root of a checkout containing this branch, the following commands produce the objects in the Lake build directory.

```bash
research="$PWD/research/nonincidence-10008"
out="$PWD/lean/.lake/build/nonincidence-10008"
mkdir -p "$out"
cd lean
lake env bash -c '
  set -eu
  research="$1"
  out="$2"
  export LEAN_PATH="$out:$LEAN_PATH"
  for module in ParityRank ParityMatching OverlapCompression CoverCompression
  do
    lean -j1 -D Elab.async=false -R "$research" -o "$out/$module.olean" "$research/$module.lean"
  done
' _ "$research" "$out"
```

The roots `Plane10008.cover_matching`, `Plane10008.exact_overlap_rank`, and `Plane10008.even_area_matching` give the 14-cell bound, the exact identity, and the 15-cell bound for an even-area rectangle. The corresponding exported proofs passed independent Lean kernel replay.

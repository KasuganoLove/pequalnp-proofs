# Uniform-template research checkpoint

## Verified result and remaining target

`TemplateResearch.lean` was compiled successfully with the repository's pinned
Lean 4.36.0 and Mathlib revision. It establishes three finite results, for every
labelled graph on **one to four vertices** (75 graphs in total):

| Template | Rules | Grammar | Verified behavior |
| --- | ---: | --- | --- |
| `baseline11` | 11 | Width two, unordered | Agrees with `threeCol` on all 75 graphs; `rightTo 4 2 baseline11 = true`. |
| `ordered9` | 9 | Width two, ordered | Correct on the other 74 graphs, but rejects the three-colourable K2 graph (`n = 2`, `m = 1`). |
| `unordered10` | 10 | Width two, unordered | Correct on the other 74 graphs, but rejects the same K2 graph. |

**L-meta-96248 remains unsolved by this work.** The eleven-rule witness exceeds
its ten-rule budget, and the shorter candidates have explicit counterexamples.
This checkpoint is not a new solution of L-meta-115651, and it makes no claim
about larger graphs or P versus NP. No official proof PR was submitted for these
research files.

The eleven-rule witness was reconstructed independently from the evaluator
semantics. On complete graphs its feedback is a four-round delayed NOT, giving
an eight-round period. The `11 * n^2` clock separates K4 from the smaller complete
graphs. Missing edges make the final existentially quantified relation true.
The Lean result verifies the complete finite claim without relying on that
informal explanation or on the C++ search.

## Kernel verification

The complete verification initially exhausted memory when the three large
Boolean calculations were evaluated directly. The final proof splits by the
finite vertex count and graph mask, uses `decide +kernel` on each individual
graph, and combines the cases with `List.all_eq_true`. It compiled with `-j1`
and **exit 0**; `TemplateResearch.olean` was generated. No compiled artifacts
are committed here.

`TemplateAxioms.lean` is a separate diagnostic file. Its observed output is in
`axioms.log`, and the pinned versions, source hash, and command results are in
`verification.json`.

- The complete baseline theorem and the two “all other graphs” theorems depend
  only on `propext`, `Classical.choice`, and `Quot.sound`.
- The two grammar theorems have no axioms.
- The two K2 counterexample theorems depend only on `propext`.

The verified formal source has SHA-256
`9f52b71feeaf06072977ff8716d137f7d5184cb4a0accea713ad6b22a06a13d0`.

From anywhere inside this checkout, first locate the script or run from the
repository root:

```bash
bash research/2026-12-01/continuation/template/verify.sh --locate
```

This only resolves the repository and `lean/` directory; it does not compile.
After preparing the pinned toolchain and Mathlib cache, reproduce the actual
verification with:

```bash
bash research/2026-12-01/continuation/template/verify.sh
```

The script finds the repository through Git, uses its normal build queue, writes
the temporary module under `lean/.lake/build`, and then checks the axioms. It
does not fetch dependencies, update Mathlib, acquire a desk lease, or submit a PR.
The observed compilation took approximately three and a half minutes in the
original environment. The source hash was retained when this checkpoint was
packaged; the expensive verification was not rerun solely to move the files.

## Search assets and limits

`search.cpp` is a bitmask evaluator and stochastic search for short rule lists.
It checks all 75 graphs and detects state cycles to avoid executing redundant
rounds. `insert_search.cpp` explores a specified insertion neighborhood around
the nine-rule ordered candidate. `baseline11.txt` is the successful eleven-rule
witness in the evaluator's machine-readable encoding. `results.json` records
the best candidates, their exact K2 counterexamples, and the explored scopes.

The searches are exploratory: they do not establish that a ten-rule witness is
impossible. In particular, the insertion enumeration used four nonconstant
atoms and 605 added-rule choices; it did not include the constant-false and
constant-true atoms. Later stochastic search did include those constants.

To reproduce the inexpensive C++ check without leaving a binary in the source
tree, run from this directory:

```bash
c++ -O3 -std=c++17 search.cpp -o /tmp/pnp-template-search
/tmp/pnp-template-search 11 1 baseline11.txt
```

The first argument is the rule count and the second is the RNG seed. Supplying
the third argument checks the encoded list and exits. Without it, stochastic
search continues until a witness is found or the process is interrupted. It
writes a found list as `solution.txt` in the working directory. The Lean source
and its recorded verification are the authoritative results in this checkpoint.

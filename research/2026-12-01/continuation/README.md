# P versus NP challenge continuation — 2026-12-01

This is a **research checkpoint**, not an official proof submission. The goal
for this session was a new accepted PR to `open-goat/pequalnp-proofs`. No new
official PR or acceptance has been obtained by this checkpoint. The concrete
circuits and finite-template results below are useful verified starting
points, but they do not meet the selected tasks' complete bounds.

## Verified results

| Direction | Actual result | Posted requirement | Status |
| --- | --- | --- | --- |
| Seven 5×5 AON circuits | Three 11-gate and four 12-gate circuits | At most 10 gates | Bound not reached |
| Ordered two-variable template, through 4 vertices | 11-rule baseline correct on all 75 graphs | At most 10 rules, L-meta-96248 | Bound not reached |
| Two smaller template candidates | 9 and 10 rules; each correct on 74 graphs, fails exactly on K2 | Correct on all 75 graphs | Counterexamples certified |
| Two-output 4×4 AO circuit, mask 862 and its complement | 16 gates, both outputs correct | At most 15 gates, L-clb-167 | Bound not reached |

The circuit proofs check the gate vocabulary, fan-in, backward references,
actual gate count, and the precise one-row/one-column promise semantics.
The template proofs use the project's actual execution clock and graph
enumeration. No claim is made about larger graphs, optimality, or P versus NP.

The Lean declarations were compiled with Lean **4.36.0** against upstream
commit **fcd3876308b3b3cfef834dd1ef336f6888a770f8** and Mathlib commit
**fc4f59e577feb1a4956671bc04ac18aaaf8cd842**. Independent axiom diagnostics
found only the standard permitted dependencies `propext`, `Classical.choice`,
and `Quot.sound`; some declarations use fewer or none. The finite proofs use
`decide +kernel`, with no `sorryAx` or `native_decide`.

## Files and reproduction

- [`circuits/`](circuits/README.md) contains seven literal witnesses, 28 Lean
  theorems, a standalone Python verifier for all 175 promise inputs, and
  portable synthesis sources. It includes exact counts and source hashes.
- [`template/`](template/README.md) contains the 11-rule verified baseline,
  both exact K2 counterexamples, proofs for the remaining 74 graphs, and a
  portable verification script. It also preserves the unsuccessful local
  SMT encoding and its `unknown`/timeout result.
- [`dual/`](dual/README.md) contains the 16-gate two-output witness, six Lean
  theorems, scalar audit, bounded local rewrites, and synthesis sources.
- [`audit/`](audit/) records the finite matrix-equivalence reuse audit,
  explicit row/column permutations, inspected official statements, and
  source PRs. It is source discovery, not a new lower-bound proof.
- [`tasks.json`](tasks.json) preserves the exact selected task statements
  and their allowed imports as observed in the official public data.
- [`desk-status.json`](desk-status.json) preserves the latest allocation
  response observed during this checkpoint.

Each subdirectory documents commands runnable from a normal clone with the
repository's pinned Lean dependencies prepared. Do not run `lake update` to
reproduce these results. Generated binaries, dependency directories, and
`.olean` files are deliberately excluded from the checkpoint.

For a quick independent check of the seven single-output circuits, run from
the repository root:

```bash
python3 research/2026-12-01/continuation/circuits/verify_witnesses.py
```

The public search and solver artifacts have narrow meanings. A heuristic
failure or timeout does not establish impossibility. Even an `unsat` result
from a restricted encoding only excludes that encoding's stated search
space; it is not a Lean certificate or a proof of the official negative
statement.

The final bounded local searches also failed to reduce the three 11-gate
AON witnesses: the permitted replacements were enumerated inside the
explicit truth-mask pools, including 8,762,400 delete-three/add-two cases.
The exact pools, independent input checks and source code are in `audit/`.
For the dual-output witness, two independent solver encodings rejected a
six-gate extension of one fixed nine-gate negative-output cone. These narrow
results suggest changing the decomposition rather than repeating the same
local search, but they establish no global gate lower bound.

## Official submission state

At **2026-12-01 09:34:25 UTC (17:34:25 Asia/Hong_Kong)**, the official
`/desk/next` endpoint reported `paused: true`, no held steps, and a requested
retry interval of 1,800 seconds. Its reason was that submitted proofs were
being checked and merged. No new lease was acquired.

The mathematical bounds above are a separate blocker: none of these larger
witnesses proves the selected exact target, even if allocation resumes.
No research file here was placed in `lean/PEqualNP/Outside/`, and no unfinished
proof was submitted upstream.

The earlier user contribution [PR #17125](https://github.com/open-goat/pequalnp-proofs/pull/17125)
was already officially accepted and merged on 2026-11-25. It is a reduction,
not a new acceptance from this session and not a proof of its unresolved
parent. Its first child, L-meta-17160, has already been handled by
[PR #22056](https://github.com/open-goat/pequalnp-proofs/pull/22056), so that
child must not be submitted again. The remaining hard child is L-meta-17162.

## What the reuse audit establishes

For the seven 5×5 matrices, all row permutations, column permutations and
transposes were enumerated, for both the original and complemented matrices.
The per-target distinct counts sum to 129,600 original masks and 129,600
complement masks. Matching against the applicable official numeric search
shards yielded no usable checked witness meeting the ten-gate AON targets.
The recorded matches include superficially similar shared-input graph
problems; those use a different promise model and were excluded.

In particular, the complement of mask 7876468 is equivalent to mask
3684274. The checked AO lower bound for that matrix,
[L-meta-9387 / PR #13525](https://github.com/open-goat/pequalnp-proofs/pull/13525),
rules out the specific construction “at most nine AO gates, then a final
NOT.” It does not rule out an internally non-monotone ten-gate AON circuit.

## Resume from current evidence

1. Refresh the official allocation and exact row status after the requested
   interval. Public-list presence alone is not current eligibility. Check
   for accepted opposite statements and already submitted real proofs.
2. Reuse these concrete witnesses and counterexamples; do not repeat broad
   searches without a new encoding or a justified mathematical idea.
3. If a witness meets an exact posted statement, construct its one-file
   official submission, run the current repository's authoritative local
   checks, and create the authorized upstream PR.
4. Distinguish submitted, checker-accepted, and merged states. Count a new
   acceptance only after the official judge reports it for the actual PR
   head. No such new acceptance is recorded here.

Official sources: [participation instructions](https://pequalnp.com/join.txt),
[repository contribution rules](https://github.com/open-goat/pequalnp-proofs/blob/main/CONTRIBUTING.md),
[public task data](https://data.pequalnp.com/data/desk/gaps.json).

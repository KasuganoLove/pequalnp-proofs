# I2047 chunk-granularity analysis

Read-only analysis of existing receipts and the existing native tree. No Lean process was started and no candidate source was changed.

## Recommendation

Proceed with the original complete 504,738-byte candidate and its unchanged checker. Larger chunks are mathematically valid, but the existing evidence does not establish enough benefit to delay the first complete strict run. If that run reveals a proof-specific time limit, a 1,500–2,000-call chunk is the next bounded experiment. A direct proof for each of the two roots has unmeasured and materially greater memory exposure.

## What is measured

`I2047SelectedBundle.build.json` records exit 0, 264.527 seconds wall, 264.439 seconds combined CPU, and 4,187,868 KiB peak RSS (approximately 3.99 GiB). The source contains 37 numerical slices, 8 expansions, 9 merges, one definitions block and one final block.

The independent-module receipts cover only 21 of the 56 modules: 14 numerical slices take 125.526 seconds wall; three merges take 11.064 seconds; three expansions take 10.735 seconds; Base takes 4.267 seconds. Those numbers include repeated process startup and imports. They cannot be assigned directly as a partition of the 264.527-second single-bundle run. No per-declaration timings exist for that bundle, so its exact root/profile/length/merge time is not known.

The native tree gives a different, useful accounting: the numerical slices contain 698,287 of 698,852 binary/unary candidates (99.919%). The 8 expanded parent nodes account for only 565 candidates. Removing the split does not remove the main search; it removes symbolic merge work and repeated reconstruction of initial/ancestor states. Native candidate counters omit initial-root enumeration and proof-elaboration costs, so 565 is not a wall-time bound on that overhead.

The actual fixed-middle-state experiment reduced pure replay 6.505→5.377 seconds and compile CPU 11.524→10.336 seconds for one 482-call slice. It demonstrates a moderate removable cost for that slice, not a whole-bundle or coarser-chunk guarantee.

## Coarser plans computed from the existing tree

These are scheduling calculations only. No new search or source generation was performed.

| Call cap | Numerical slices | Expansions | Merges | Largest slice calls | Largest slice candidates |
|---:|---:|---:|---:|---:|---:|
| 750 | 37 | 8 | 9 | 746 | 35,155 |
| 1000 | 27 | 7 | 8 | 995 | 51,725 |
| 1500 | 18 | 4 | 5 | 1499 | 68,957 |
| 2000 | 12 | 3 | 4 | 1980 | 81,098 |
| 3000 | 8 | 2 | 3 | 2933 | 119,763 |
| 5000 | 4 | 1 | 2 | 4724 | 187,708 |

For cap 2,000, the slices still execute 698,643 candidates, compared with698,287 at cap 750. The plan is smaller because it combines proofs, not because it discovers a shorter search. The separate maxima for a numerical slice would rise from 746 calls and 35,155 candidates to 1,980 calls and 81,098 candidates.

## Memory limits and direct roots

The two roots individually cost 4,298 calls/140,153 candidates and 13,735 calls/558,699 candidates. The second is much larger than the previously tested 4,234-call/115,727-candidate node in `Root4055ScopedSubs`, and uses 44 packed lanes rather than 19. The latter module's 5.20 GiB peak is a whole 113-node-module measurement; it does not establish a per-node memory curve. Therefore neither a linear memory estimate nor a claim that a 13,735-call direct proof stays below 6.5 GiB is justified.

The 1,980-call plan is below that previously successful node in calls and candidates, but its 44-lane records are wider. It is a reasonable later experiment, not a verified safe replacement. The existing 750-call bound is a generator scheduling choice, not a premise of the generic proof theorem; changing it is logically permissible only with fresh kernel checking of the resulting numerical statements.

# Rebuilding the saved candidate

The canonical self-contained submission candidate is
`size-audit/FinalCompact124910.lean`.
Its only import is `PEqualNP.Defs`; no research module import or binary artifact
is needed to check that file in the pinned project tree.

At checkpoint v5 it is 504,738 UTF-8 bytes with SHA-256
`7364c5f998e3b736f738a89d5ad94b8f0762c915dbd7fbd52c6c02b12a233580`.
It has passed the static reader. Its complete single-file build and strict
checker replay have not yet passed in this snapshot.

## Regenerating the source

The research scripts expect a scratch layout rather than the checkpoint's Git
storage layout. In a fresh directory `W`:

1. Copy the saved `research/2026-12-02/one-not-124910/` directory to `W/pnp-dec2/`.
2. Place or link the pinned project checkout at `W/pequalnp-proofs/`.
3. Copy `W/pnp-dec2/not-budget-compute/Baseline125422.lean` to
   `W/dec2-V_meta_125422__k13.lean`.
4. Copy `W/pnp-dec2/not-budget-assembly/rebuild-inputs124910.json` to
   `W/pnp-dec2/lease-L-meta-124910.json`. This is only a public template/import
   snapshot for source generation; it does not create or renew a lease.
5. Run:

```bash
python W/pnp-dec2/not-budget-assembly/measure_complete_sources.py --official-final
```

The generator imports `assemble124910_ni.py`, `assemble124910.py`, and
`compact_sources.py`; it also loads
`dependency-pruning/prune_baseline.py`. All of these sources are in the
checkpoint. The complete local Lean import closure is preserved there as well.

This command generates the compact final source, the shared compact core,
static intermediate variants, and the source-size report. The checkpoint saves
the canonical final source instead of duplicating every large intermediate
variant. The command performs static checks, not a Lean build.

`compact-verification.json` records the already completed checks of the shared
compact core and a transformed 29-node numerical sample. Those checks do not
replace the complete strict check described in
`submission-prep/submission-record124910.md`.

## Evidence status

All fifteen modular projection certificates and the exact-value template in
`ExactFinal124910.lean` have passed Lean with only `propext`, `Classical.choice`,
and `Quot.sound`. The runtime report records the additional kernel replay cost
that still threatens the official 20-minute limit. The completed I3927 A/B
precomputation experiment did not improve total cost and has not been applied
to the candidate.

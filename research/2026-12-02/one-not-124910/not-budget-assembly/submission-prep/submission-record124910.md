# Prepared submission record for L-meta-124910

This is a local preparation record. No PR, branch push, lease operation, or official checker run was performed by this preparation step.

- Target path: `lean/PEqualNP/Outside/V_meta_124910__k14.lean`
- Target declaration: `PEqualNP.Outside.V_meta_124910__k14`
- Exact value: 14
- Current prepared source: `/workspace/scratch/911358bbbac2/pnp-dec2/not-budget-assembly/size-audit/FinalCompact124910.lean`
- Current prepared source bytes: 504738
- Current prepared SHA-256: `7364c5f998e3b736f738a89d5ad94b8f0762c915dbd7fbd52c6c02b12a233580`
- Independent statement file: `/workspace/scratch/911358bbbac2/pnp-dec2/not-budget-assembly/submission-prep/L-meta-124910-k14.statement.lean`
- Statement SHA-256: `24997a6438d9cd81e1c4784c68f1bc4a65d223be69cc906283dee8bca6e34e86`
- New base examined: `882928287d177787c802c200da66749263d6b8a0`
- Current research repo HEAD examined: `813fcea924862815ea7be10d8bf3374f241e6261`

The source passes the current text guard and size/import/namespace checks. The shared compact core and a 29-node compact numerical sample have been recompiled with standard axioms only. The complete compact file still needs its final strict check; this record does not claim an official checker result.

## Commands for the submitting agent

Run the official checker only after the final source is copied to the target path in the chosen project tree. The checker is unchanged; use a statement file containing only the exact expression above. With this repository as both the checker and judged tree:

```bash
cd /workspace/scratch/911358bbbac2/pequalnp-proofs
python tools/outside-read.py --all lean/PEqualNP/Outside/V_meta_124910__k14.lean
node tools/check-lean.mjs lean/PEqualNP/Outside/V_meta_124910__k14.lean /workspace/scratch/911358bbbac2/pnp-dec2/not-budget-assembly/submission-prep/L-meta-124910-k14.statement.lean check
```

If an isolated judged tree is used, the documented checker parameter is:

```bash
PEQUALNP_REPO_ROOT=/absolute/path/to/judged-tree node /workspace/scratch/911358bbbac2/pequalnp-proofs/tools/check-lean.mjs /absolute/path/to/judged-tree/lean/PEqualNP/Outside/V_meta_124910__k14.lean /workspace/scratch/911358bbbac2/pnp-dec2/not-budget-assembly/submission-prep/L-meta-124910-k14.statement.lean check
```

`tools/pnp.sh check L-meta-124910` performs the client-side build/format check and records the exact source hash. It is not the stricter project checker above. `tools/pnp.sh submit L-meta-124910` is a remote write and remains owned by the root agent, after a current lease/open-gap check and successful final validation.

The PR must add exactly the one target file. The prepared body makes no runtime or acceptance claim. Add the actual strict-check receipt once available; do not describe a timeout or memory fault as a refutation.

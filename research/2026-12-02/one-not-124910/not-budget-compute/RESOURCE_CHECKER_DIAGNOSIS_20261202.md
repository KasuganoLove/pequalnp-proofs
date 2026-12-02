# Official checker resource diagnosis

The unchanged official checker accepted the `True` probe after the complete pinned Lean toolchain was moved out of tmpfs. This establishes a functioning local checker baseline. It is not acceptance of the challenge certificate or an official PR.

## Observed result

| Measure | Completed post-repair probe |
|---|---:|
| Exit | 0, `ACCEPTED (check)` |
| Wall time | 179.5865 seconds |
| User CPU | 33.6824 seconds |
| System CPU | 65.7897 seconds |
| Peak RSS, after normal process wait | 7,146,112 KiB (6.815 GiB) |
| Kernel constants rechecked | 2,147 |
| Axioms of `True` theorem | none |

The original `node tools/check-lean.mjs` command built the verifier, built the proof and definitions root, loaded the compiled file, emitted its manifest, and accepted the statement. It completed the normal checker path. The log and machine receipt are `ResourceProbe124910.after-move.log` and `ResourceProbe124910.after-move.json`.

## Evidence before repair

Direct monitoring of the binary itself showed active CPU use and repeated file-page waits. At the final complete old-environment sample (256.896 seconds), the binary had used 114.72 CPU seconds and read 126.47 GiB. The old monitor subsequently encountered a permission race while reading `/proc/<pid>/fd`, so it did not collect the child exit status. That monitoring failure is not a verifier verdict, an OOM determination, or evidence of deadlock. Sleeping parent Lake processes were waiting for the active child.

## Environment repair and integrity

The original toolchain was `/home/agent/.elan/toolchains/leanprover--lean4---v4.36.0`, on tmpfs. The exact same tree is now at `/workspace/scratch/911358bbbac2/pnp-toolchains/leanprover--lean4---v4.36.0`, with a symlink at its original absolute path.

The move preserved 18,248 regular files, 3,216,410,722 bytes, and all 18,900 manifest entries. Relative paths, kinds, modes, sizes, symlink targets and SHA256 hashes matched before and after. The full local manifests are `toolchain-relocation-manifest-before.json` and `toolchain-relocation-manifest-after.json`. The relocation report records disk capacity and both Lean/Lake sysroot results. Lean remains 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

Shmem fell from 3,241,060 KiB to 56,812 KiB, freeing approximately 3.04 GiB. No library was removed or trimmed. The three committed build configuration files, checker sources, build queue script, Lake shim and compiled verifier were byte-identical before and after the move and after the completed checker run. Source files also matched repository HEAD.

## Practical consequence

This repair removed a concrete memory pressure source and allowed the unchanged checker to finish. Cache state changed as part of the move and rerun, so this is not a controlled single-variable performance experiment.

The completed `True` probe already costs about three minutes and peaks above 6.5 GiB on this local machine. Full certificate compilation and kernel replay add to this cost. Earlier 15-second CPU and 2.77-GiB figures from a killed parent process group were incomplete accounting and must not be used as verifier resource estimates. The full candidate still requires an actual end-to-end check; these observations make no guarantee about the official runner's time or memory outcome.

The diagnostic Lean window is released. No additional heavy process remains from this task.

# Checkpoint v6 additions

This increment retains the completed environment-repair diagnosis, the original True checker log and a compact receipt; the relocation script can reproduce the full local integrity manifest. Large toolchain manifests and detailed process samples are deliberately omitted.

The fixed-middle-state experiment and the two ten-lane I2047 probes are retained with their exact checked Lean sources and replay logs. The middle-state experiment was not generalized. The ten-lane probes do not establish a complete replacement certificate. Budget95's same-root 21-lane/10-lane comparison passed for both variants and reduced pure replay 10.516 to 8.302 seconds on that root; the full alternative remains unverified and was not applied to the formal candidate.

The complete experimental Lean sources can be compiled directly using the same pinned project and the already saved generic modules. The saved runners reproduce checks and replay measurements; broad native exploration dumps are unnecessary. I2047DirectChunksBase is included to close the middle-state probes' import dependency.

The optional budget95 fallback is preserved as a small rebuild_fallback.py plus seven exact text edits. It reconstructs the 504229-byte alternative from the immutable 504738-byte canonical source and verifies both SHA256 hashes, without retaining a second large source. Its PLAIN screen passed; the full fallback has not been Lean checked or applied.

The full-check runner, actual static closure guard artifacts, original checker log and summarized terminal whole-file receipt are saved. Read STATUS.json and the terminal receipt for the exact outcome. A local acceptance does not itself create an official PR or establish official-runner resource compliance. v5 retains the canonical 504738-byte candidate and all mathematical source dependencies unchanged.

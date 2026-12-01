#!/usr/bin/env bash
set -euo pipefail

proof_dir="$(cd "$(dirname "$0")" && pwd)"
repo_root="$(git -C "$proof_dir" rev-parse --show-toplevel)"
lean_dir="$repo_root/lean"

if [[ ! -f "$lean_dir/lakefile.toml" || ! -f "$lean_dir/lean-toolchain" ]]; then
  echo "The repository's pinned Lean project was not found." >&2
  exit 2
fi

case "${1:-}" in
  --locate)
    printf 'proof_dir=%s\nrepo_root=%s\nlean_dir=%s\n' "$proof_dir" "$repo_root" "$lean_dir"
    exit 0
    ;;
  "") ;;
  *) echo "Usage: bash verify.sh [--locate]" >&2; exit 2 ;;
esac

if ! command -v lean >/dev/null 2>&1; then
  if [[ -x "$HOME/.elan/bin/lean" ]]; then
    export PATH="$HOME/.elan/bin:$PATH"
  else
    echo "Lean/elan is not on PATH. Prepare the pinned project environment first." >&2
    exit 2
  fi
fi

cd "$lean_dir"
export LAKE_ARTIFACT_CACHE=false

lean --version
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD

"$repo_root/tools/build.sh" --lake env lean -j1 \
  --root="$proof_dir" \
  -o .lake/build/lib/lean/TemplateResearch.olean \
  "$proof_dir/TemplateResearch.lean"

"$repo_root/tools/build.sh" --lake env lean -j1 \
  --root="$proof_dir" \
  "$proof_dir/TemplateAxioms.lean"

sha256sum "$proof_dir/TemplateResearch.lean"

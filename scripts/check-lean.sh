#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cd "$root"
[[ $# -gt 0 ]] || { echo 'Usage: bash scripts/check-lean.sh A01Selector B06ArchiveDispatch (dependencies first)' >&2; exit 1; }
[[ -d .workspace/formal-conjectures && -d .workspace/elan ]] || { echo 'Missing pinned workspace' >&2; exit 1; }
# Serialize shared Lean/cache access, but isolate all generated modules and logs per worktree.
lock="$(realpath -e .workspace)/.stellix-lean.lock"
exec flock "$lock" nix develop -c bash scripts/check-lean-inner.sh "$@"

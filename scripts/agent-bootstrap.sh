#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cd "$root"
lane="${1:-}"
case "$lane" in constructive|negative) ;; *) echo 'Usage: bash scripts/agent-bootstrap.sh constructive|negative' >&2; exit 1;; esac
[[ "$(git branch --show-current)" == "agent/$lane" ]] || { echo "Wrong branch: expected agent/$lane" >&2; exit 1; }
[[ -f archive/lemora/IMPORT_RECEIPT.md ]] || { echo 'Missing migration receipt' >&2; exit 1; }
git merge-base --is-ancestor 6ba3ac428b22883dffd7b87fd4d57b9ff758a6d6 HEAD
[[ -d .workspace/formal-conjectures && -d .workspace/elan ]] || { echo 'Shared workspace missing; locate and link existing Lemora cache as described in coordination/BOOTSTRAP.md' >&2; exit 1; }
bash scripts/link-workspace.sh "$(realpath -e .workspace)"
# Do not require network to verify the already checked-out baseline.
# Fetch/push at research checkpoints when connectivity permits.
mkdir -p .stellix/bootstrap
receipt=".stellix/bootstrap/$lane.receipt"
rm -f "$receipt"
{
  echo "Lane: $lane"
  echo "Branch: $(git branch --show-current)"
  echo "Commit: $(git rev-parse HEAD)"
  echo "Cached origin main (not refreshed): $(git rev-parse origin/main)"
  echo "Workspace: $(realpath -e .workspace)"
  echo "UTC: $(date -u +%FT%TZ)"
  bash scripts/locked-lean.sh mathlib-smoke | tee .stellix/bootstrap/mathlib.log
  if grep -E 'sorryAx|Lean.ofReduceBool|trustCompiler|declaration uses .sorry.' .stellix/bootstrap/mathlib.log; then exit 1; fi
  grep -Fq 'lemora_mathlib_smoke' .stellix/bootstrap/mathlib.log
  nix develop .#search -c cargo test --locked --release --lib --manifest-path problems/wolfram-s-combinator/search/Cargo.toml | tee .stellix/bootstrap/rust.log
  echo 'Bootstrap smoke passed. This is not a replay of all inherited proofs.'
} 2>&1 | tee .stellix/bootstrap/last-run.log
cp .stellix/bootstrap/last-run.log "$receipt"
echo "Receipt: $receipt (local, ignored). Record exact results and baseline in coordination/lanes/$lane.md."

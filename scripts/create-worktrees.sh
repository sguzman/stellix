#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cd "$root"
[[ -f archive/lemora/IMPORT_RECEIPT.md ]] || { echo 'Import not verified'; exit 1; }
git fetch origin main
for lane in constructive negative; do
  path="$(dirname "$root")/stellix-$lane"
  branch="agent/$lane"
  [[ ! -e "$path" ]] || { echo "Already exists: $path (inspect manually)"; continue; }
  if git show-ref --verify --quiet "refs/heads/$branch"; then git worktree add "$path" "$branch"
  elif git show-ref --verify --quiet "refs/remotes/origin/$branch"; then git worktree add --track -b "$branch" "$path" "origin/$branch"
  else git worktree add -b "$branch" "$path" origin/main; fi
  printf 'Start Codex in %s and use coordination/prompts/%s.md\n' "$path" "$lane"
done
git worktree list

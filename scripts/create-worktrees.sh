#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cd "$root"
[[ "$(git branch --show-current)" == main ]] || { echo 'Run from the primary Stellix main checkout' >&2; exit 1; }
[[ -f archive/lemora/IMPORT_RECEIPT.md ]] || { echo 'Import not verified' >&2; exit 1; }
git fetch origin
common="$(git rev-parse --path-format=absolute --git-common-dir)"
for lane in constructive negative; do
  path="$(dirname "$root")/stellix-$lane"
  branch="agent/$lane"
  if [[ -e "$path" || -L "$path" ]]; then
    [[ "$(git -C "$path" rev-parse --path-format=absolute --git-common-dir 2>/dev/null)" == "$common" && "$(git -C "$path" branch --show-current)" == "$branch" ]] || { echo "Unexpected existing path/branch: $path; refusing to overwrite" >&2; exit 1; }
    echo "Reusing $path"
  elif git show-ref --verify --quiet "refs/heads/$branch"; then
    git worktree add "$path" "$branch"
  elif git show-ref --verify --quiet "refs/remotes/origin/$branch"; then
    git worktree add --track -b "$branch" "$path" "origin/$branch"
  else
    git worktree add -b "$branch" "$path" origin/main
  fi
done
git worktree list

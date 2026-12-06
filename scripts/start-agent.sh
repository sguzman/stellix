#!/usr/bin/env bash
# Create or resume one assigned worktree, entirely from local Git objects.
set -euo pipefail
lane="${1:-}"
case "$lane" in constructive|negative) ;; *) echo 'Usage: bash scripts/start-agent.sh constructive|negative (additional lanes require a queue assignment)' >&2; exit 1;; esac
root="$(git rev-parse --show-toplevel)"
cd "$root"
[[ "$(git branch --show-current)" == main ]] || { echo 'Run in the original Stellix checkout on main' >&2; exit 1; }
[[ -f archive/lemora/IMPORT_RECEIPT.md ]] || { echo 'Verified import missing' >&2; exit 1; }
common="$(git rev-parse --path-format=absolute --git-common-dir)"
exec 9>"$common/stellix-worktrees.lock"
flock 9
branch="agent/$lane"
path="$(dirname "$root")/stellix-$lane"
# Resume an existing registered worktree, even if an older setup chose another path.
registered="$(git worktree list --porcelain | awk -v b="refs/heads/$branch" '/^worktree /{p=substr($0,10)} $0=="branch " b{print p;exit}')"
if [[ -n "$registered" ]]; then
  path="$registered"
elif [[ -e "$path" || -L "$path" ]]; then
  echo "Unexpected path exists: $path; refusing to overwrite" >&2; exit 1
elif git show-ref --verify --quiet "refs/heads/$branch"; then
  git worktree add "$path" "$branch"
elif git show-ref --verify --quiet "refs/remotes/origin/$branch"; then
  git worktree add --track -b "$branch" "$path" "origin/$branch"
else
  # Use checked-out main, not an automatically fetched ref. No network here.
  git worktree add -b "$branch" "$path" HEAD
fi
[[ "$(git -C "$path" rev-parse --path-format=absolute --git-common-dir)" == "$common" && "$(git -C "$path" branch --show-current)" == "$branch" ]] || { echo 'Worktree verification failed' >&2; exit 1; }
# Reuse only a matching existing cache. Never prepare/download a new one here.
arg="${2:-${STELLIX_LEMORA_WORKSPACE:-}}"
if [[ -n "$arg" ]]; then
  [[ -d "$arg/.workspace" ]] && arg="$arg/.workspace"
  candidates=("$arg")
else
  candidates=("$path/.workspace" "$root/.workspace" "$(dirname "$root")/lemora/.workspace" "$HOME/Code/Math/lemora/.workspace")
fi
linked=0
for candidate in "${candidates[@]}"; do
  [[ -d "$candidate/formal-conjectures" && -d "$candidate/elan" ]] || continue
  if (cd "$path"; bash scripts/link-workspace.sh "$candidate"); then linked=1; break; fi
done
printf '\nWORKTREE=%s\nBRANCH=%s\nPROMPT=%s/coordination/prompts/%s.md\n' "$path" "$branch" "$path" "$lane"
if (( ! linked )); then
  echo 'Worktree ready, but matching cache not located. Agent should locate existing Lemora .workspace and link it; do not download another cache.' >&2
fi
echo 'No network used to create worktree. Do not launch two live agents on the same lane.'

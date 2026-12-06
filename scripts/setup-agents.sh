#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cd "$root"
[[ "$(git branch --show-current)" == main ]] || { echo 'Run in primary Stellix main checkout' >&2; exit 1; }
[[ -z "$(git status --porcelain)" ]] || { echo 'Primary checkout has local changes; preserve them first' >&2; exit 1; }
git fetch origin
git merge --ff-only origin/main
[[ "$(git rev-parse HEAD)" == "$(git rev-parse origin/main)" ]] || { echo 'Primary main differs from origin/main' >&2; exit 1; }
[[ -f archive/lemora/IMPORT_RECEIPT.md ]] || { echo 'Missing verified migration receipt' >&2; exit 1; }
git merge-base --is-ancestor 6ba3ac428b22883dffd7b87fd4d57b9ff758a6d6 HEAD || { echo 'Missing verified import commit' >&2; exit 1; }
arg="${1:-}"
if [[ "$arg" == --fresh ]]; then
  [[ ! -L .workspace ]] || { echo "Existing shared workspace link; refusing fresh setup over it" >&2; exit 1; }
  echo 'Preparing one shared workspace using inherited pins (may download dependencies).'
  bash scripts/locked-lean.sh setup
  cache="$(realpath -e .workspace)"
else
  cache=""
  if [[ -n "$arg" ]]; then
    [[ -d "$arg/.workspace" ]] && arg="$arg/.workspace"
    candidates=("$arg")
  elif [[ -n "${STELLIX_LEMORA_WORKSPACE:-}" ]]; then
    candidates=("$STELLIX_LEMORA_WORKSPACE")
  else
    candidates=("$root/.workspace" "$(dirname "$root")/lemora/.workspace" "$HOME/Code/Math/lemora/.workspace")
  fi
  for candidate in "${candidates[@]}"; do
    [[ -d "$candidate/formal-conjectures" && -d "$candidate/elan" ]] || continue
    resolved="$(realpath -e "$candidate")"
    if cmp -s "$root/config/upstream.json" "$(dirname "$resolved")/config/upstream.json" && cmp -s "$root/config/oma-lite.json" "$(dirname "$resolved")/config/oma-lite.json"; then
      cache="$resolved"
      break
    fi
  done
  [[ -n "$cache" ]] || { echo 'No matching prepared cache found. Locate existing Lemora checkout and pass its path, or explicitly use --fresh. No downloads started.' >&2; exit 1; }
  bash scripts/link-workspace.sh "$cache"
fi
bash scripts/create-worktrees.sh
for lane in constructive negative; do
  path="$(dirname "$root")/stellix-$lane"
  (cd "$path"; bash scripts/link-workspace.sh "$cache")
done
printf '\nShared cache: %s\n' "$cache"
for lane in constructive negative; do
  printf '\nCodex %s directory: %s\nPrompt: coordination/prompts/%s.md\n' "$lane" "$(dirname "$root")/stellix-$lane" "$lane"
done
echo 'Directories ready. Each agent must run its own agent-bootstrap.sh before research. No agents were launched.'

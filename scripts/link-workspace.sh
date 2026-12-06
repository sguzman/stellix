#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cache="$(realpath "${1:?provide existing Lemora .workspace path}")"
[[ -d "$cache" && -d "$cache/formal-conjectures" && -d "$cache/elan" ]] || { echo "Not a prepared workspace"; exit 1; }
[[ ! -e "$root/.workspace" && ! -L "$root/.workspace" ]] || { echo "Existing workspace; refusing overwrite"; exit 1; }
for f in upstream.json oma-lite.json; do cmp "$root/config/$f" "$(dirname "$cache")/config/$f" || { echo "Pin mismatch"; exit 1; }; done
ln -s "$cache" "$root/.workspace"
printf 'Linked %s; use scripts/locked-lean.sh for setup/Lean.\n' "$cache"

#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cache="$(realpath -e "${1:?provide existing .workspace path}")"
[[ -d "$cache/formal-conjectures" && -d "$cache/elan" ]] || { echo "Not a prepared workspace: $cache" >&2; exit 1; }
for f in upstream.json oma-lite.json; do
  cmp -s "$root/config/$f" "$(dirname "$cache")/config/$f" || { echo "Pin mismatch or missing source config: $f" >&2; exit 1; }
done
if [[ -e "$root/.workspace" || -L "$root/.workspace" ]]; then
  [[ "$(realpath -e "$root/.workspace")" == "$cache" ]] || { echo 'Existing workspace differs; refusing overwrite' >&2; exit 1; }
  echo "Reusing $cache"
else
  ln -s "$cache" "$root/.workspace"
  echo "Linked $cache"
fi

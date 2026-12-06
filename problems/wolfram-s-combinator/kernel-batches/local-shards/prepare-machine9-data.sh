#!/usr/bin/env bash
set -euo pipefail

# Cache the exact finite transition data without compiling its large certificate.
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
draft="$root/problems/wolfram-s-combinator/Frontier14BacklogDraft.lean.txt"
cd "$fc"

module="Frontier14Machine9Data"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Core.olean "$draft" | sha256sum | cut -d ' ' -f 1)
key="machine9-data-v1 inputs-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  cat "$log"
  exit 0
fi

{
  echo 'import Frontier14Core'
  echo 'namespace Lemora.PureS'
  awk '/^-- MACHINE 9: Comp\(D1\)$/{copy=1} copy && /^set_option maxRecDepth 100000 in$/{exit} copy{print}' "$draft"
  echo 'end Lemora.PureS'
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
printf '%s' "$key" > "$cache_key"

#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned formal-conjectures checkout. Extracts the exact tracked
# machine data used by the verified Shared117 Operand64 target.
draft=/home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/Frontier14OperandDraft.lean.txt
module="Frontier14Operand64Data"
source="$module.lean"
output="$module.olean"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Core.olean "$draft" | sha256sum | cut -d ' ' -f 1)
key="operand64-data-v1 inputs-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  exit 0
fi

{
  echo 'import Frontier14Core'
  echo 'namespace Lemora.PureS'
  sed -n '6,58p' "$draft"
  echo 'end Lemora.PureS'
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source"
printf '%s' "$key" > "$cache_key"

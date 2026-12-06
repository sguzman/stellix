#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned formal-conjectures checkout. Extract only Operand65's
# finite table, masks, relations, and ObservationCertificate statement.
draft=/home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/Frontier14OperandDraft.lean.txt
module="Frontier14Operand65Data"
source="$module.lean"
output="$module.olean"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Core.olean "$draft" | sha256sum | cut -d ' ' -f 1)
key="operand65-data-v1 inputs-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  exit 0
fi

{
  echo 'import Frontier14Core'
  echo 'namespace Lemora.PureS'
  # Keep only table, masks, and relation/accept predicates. The certificate
  # belongs in the final module, where its root field can use the shard proof.
  sed -n '/^-- Residual19 line 2; seed long-exit-2$/,/^set_option maxRecDepth 100000 in$/p' "$draft" |
    sed '$d'
  echo 'end Lemora.PureS'
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source"
printf '%s' "$key" > "$cache_key"

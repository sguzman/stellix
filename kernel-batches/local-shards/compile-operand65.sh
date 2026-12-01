#!/usr/bin/env bash
set -euo pipefail

# Final certificate module. Requires prepared data and the assembled root.
draft=/home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/Frontier14OperandDraft.lean.txt
module="Frontier14Operand65Local"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Operand65Root.olean "$draft" | sha256sum | cut -d ' ' -f 1)
key="operand65-v1 inputs-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  [[ -f "$log" ]] && cat "$log"
  exit 0
fi

{
  cat <<'EOF'
import Frontier14Operand65Root
namespace Lemora.PureS
EOF
  sed -n '/^-- Residual19 line 2; seed long-exit-2$/,/^#print axioms f14Operand65_protected$/p' "$draft" |
    sed -n '/^set_option maxRecDepth 100000 in$/,$p' |
    sed -e '/apply permanently_protected_predecessor f14Operand65_entry/d' \
        -e 's/f14Operand65Entry)/f14Operand65Input)/' \
        -e 's/root := by decide/root := f14Operand65Root/'
  echo 'end Lemora.PureS'
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
for theorem in f14Operand65Certificate f14Operand65_entry f14Operand65_protected; do
  grep -Fq "Lemora.PureS.$theorem'" "$log"
done
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
  echo "proof or axiom audit failure in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

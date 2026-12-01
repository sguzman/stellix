#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned formal-conjectures checkout. The exact certificate data
# and theorem statements come from the tracked Frontier14OperandDraft source.
draft=/home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/Frontier14OperandDraft.lean.txt
module="Frontier14Operand64Local"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Operand64Root.olean "$draft" | sha256sum | cut -d ' ' -f 1)
key="operand64-v1 inputs-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  [[ -f "$log" ]] && cat "$log"
  exit 0
fi

{
  cat <<'EOF'
import Frontier14Operand64Root
namespace Lemora.PureS
EOF
  # Root imports the prepared data module, so include only the certificate,
  # entry, and theorem section (the draft's lines 59-90).
  sed -n '59,90p' "$draft" |
    sed -e '/apply permanently_protected_predecessor f14Operand64_entry/d' -e 's/f14Operand64Entry)/f14Operand64Input)/' -e 's/root := by decide/root := f14Operand64Root/'
  echo 'end Lemora.PureS'
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
for theorem in f14Operand64Certificate f14Operand64_entry f14Operand64_protected; do
  grep -Fq "Lemora.PureS.$theorem'" "$log"
done
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
  echo "proof or axiom audit failure in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned formal-conjectures checkout after rows 0..34 compile.
module="Frontier14Operand65Root"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
expected_axioms="depends on axioms: [propext, Classical.choice, Quot.sound]"

data_fingerprint=$(sha256sum Frontier14Operand65Data.olean | cut -d ' ' -f 1)
for row in {0..34}; do
  part="Frontier14Operand65Root${row}"
  expected_key="operand65-root-v1 row=$row data-sha256=$data_fingerprint lean=leanprover/lean4:v4.33.1"
  [[ -s "$part.lean" && -s "$part.olean" && -s "$part.log" && -s "$part.cache-key" ]]
  [[ $(cat "$part.cache-key") == "$expected_key" ]]
  grep -Fq "$expected_axioms" "$part.log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler' "$part.log"; then
    echo "forbidden axiom in $part.log" >&2
    exit 1
  fi
done

input_fingerprint=$(sha256sum Frontier14Operand65Data.olean Frontier14Operand65Root{0..34}.olean | sha256sum | cut -d ' ' -f 1)
key="operand65-root-assemble-v1 rows=0..34 inputs-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  [[ -f "$log" ]] && cat "$log"
  exit 0
fi

{
  echo 'import Frontier14Operand65Data'
  for row in {0..34}; do
    echo "import Frontier14Operand65Root${row}"
  done
  cat <<'EOF'
namespace Lemora.PureS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f14Operand65Root : ∀ x y z, f14Operand65HeadRel
    (f14Operand65Op (f14Operand65Op (f14Operand65Op 0 x) y) z)
    (f14Operand65Op (f14Operand65Op x z) (f14Operand65Op y z)) := by
  intro x y z
  fin_cases x
EOF
  for row in {0..34}; do
    echo "  · exact f14Operand65Root${row} y z"
  done
  cat <<'EOF'
#print axioms f14Operand65Root
end Lemora.PureS
EOF
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
grep -Fq "f14Operand65Root'" "$log"
grep -Fq "$expected_axioms" "$log"
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler' "$log"; then
  echo "forbidden axiom in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned formal-conjectures checkout after root rows 0..43 have
# compiled. Audit the row cache keys and axiom logs before assembly.
module="Frontier14Operand64Root"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
expected_axioms="depends on axioms: [propext, Classical.choice, Quot.sound]"

data_fingerprint=$(sha256sum Frontier14Operand64Data.olean | cut -d ' ' -f 1)
for row in {0..43}; do
  part="Frontier14Operand64Root\${row}"
  expected_key="operand64-root-v1 row=$row data-sha256=$data_fingerprint lean=leanprover/lean4:v4.33.1"
  [[ -s "$part.lean" && -s "$part.olean" && -s "$part.log" && -s "$part.cache-key" ]]
  [[ $(cat "$part.cache-key") == "$expected_key" ]]
  grep -Fq "$expected_axioms" "$part.log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler' "$part.log"; then
    echo "forbidden axiom in $part.log" >&2
    exit 1
  fi
done

input_fingerprint=$(sha256sum Frontier14Operand64Data.olean Frontier14Operand64Root{0..43}.olean | sha256sum | cut -d ' ' -f 1)
key="operand64-root-assemble-v1 rows=0..43 inputs-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  [[ -f "$log" ]] && cat "$log"
  exit 0
fi

{
  echo 'import Frontier14Operand64Data'
  for row in {0..43}; do
    echo "import Frontier14Operand64Root\${row}"
  done
  cat <<'EOF'
namespace Lemora.PureS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f14Operand64Root : ∀ x y z, f14Operand64HeadRel
    (f14Operand64Op (f14Operand64Op (f14Operand64Op 0 x) y) z)
    (f14Operand64Op (f14Operand64Op x z) (f14Operand64Op y z)) := by
  intro x y z
  fin_cases x
EOF
  for row in {0..43}; do
    echo "  · exact f14Operand64Root\${row} y z"
  done
  cat <<'EOF'
#print axioms f14Operand64Root
end Lemora.PureS
EOF
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
grep -Fq "f14Operand64Root'" "$log"
grep -Fq "$expected_axioms" "$log"
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler' "$log"; then
  echo "forbidden axiom in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

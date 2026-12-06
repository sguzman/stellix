#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned formal-conjectures checkout after
# prepare-operand64-data.sh succeeds. One process proves a fixed first-state
# row containing 44^2 = 1,936 finite cases.
row=${1:?usage: compile-operand64-root-row.sh ROW}
if [[ ! $row =~ ^[0-9]+$ ]] || (( row >= 44 )); then
  echo "row must be an integer in [0,43]" >&2
  exit 2
fi

module="Frontier14Operand64Root${row}"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Operand64Data.olean | cut -d ' ' -f 1)
key="operand64-root-v1 row=$row data-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  [[ -f "$log" ]] && cat "$log"
  exit 0
fi

cat > "$source" <<EOF
import Frontier14Operand64Data
namespace Lemora.PureS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f14Operand64Root${row} : ∀ y z, f14Operand64HeadRel
    (f14Operand64Op (f14Operand64Op
      (f14Operand64Op 0 (${row} : Fin 44)) y) z)
    (f14Operand64Op (f14Operand64Op (${row} : Fin 44) z)
      (f14Operand64Op y z)) := by
  intro y z
  fin_cases y
  all_goals fin_cases z
  all_goals decide
#print axioms f14Operand64Root${row}
end Lemora.PureS
EOF

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
grep -Fq "Lemora.PureS.f14Operand64Root${row}'" "$log"
grep -Fq 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log"
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler' "$log"; then
  echo "forbidden axiom in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned formal-conjectures checkout after prepare-operand65-data.sh.
# Each row proves one first-state case with 35^2 = 1,225 finite subgoals.
row=${1:?usage: compile-operand65-root-row.sh ROW}
if [[ ! $row =~ ^[0-9]+$ ]] || (( row >= 35 )); then
  echo "row must be an integer in [0,34]" >&2
  exit 2
fi

module="Frontier14Operand65Root${row}"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Operand65Data.olean | cut -d ' ' -f 1)
key="operand65-root-v1 row=$row data-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  [[ -f "$log" ]] && cat "$log"
  exit 0
fi

cat > "$source" <<EOF
import Frontier14Operand65Data
namespace Lemora.PureS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f14Operand65Root${row} : ∀ y z, f14Operand65HeadRel
    (f14Operand65Op (f14Operand65Op
      (f14Operand65Op 0 (${row} : Fin 35)) y) z)
    (f14Operand65Op (f14Operand65Op (${row} : Fin 35) z)
      (f14Operand65Op y z)) := by
  intro y z
  fin_cases y
  all_goals fin_cases z
  all_goals decide
#print axioms f14Operand65Root${row}
end Lemora.PureS
EOF

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
grep -Fq "Lemora.PureS.f14Operand65Root${row}'" "$log"
grep -Fq 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log"
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler' "$log"; then
  echo "forbidden axiom in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

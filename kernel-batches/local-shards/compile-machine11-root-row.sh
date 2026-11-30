#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned formal-conjectures checkout after Frontier14Machine11.olean
# has been built. One process proves one fixed first-argument row (49^2 cases).
row=${1:?usage: compile-machine11-root-row.sh ROW}
if [[ ! $row =~ ^[0-9]+$ ]] || (( row >= 49 )); then
  echo "row must be an integer in [0,48]" >&2
  exit 2
fi

module="Frontier14Root${row}"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
key="machine11-root-v2 fixed-s0=0 row=$row states=49 lean=leanprover/lean4:v4.33.1"

if [[ -s $output && -s $source && -s $cache_key ]] &&
   [[ $(cat "$cache_key") == "$key" ]] &&
   [[ $output -nt $source ]]; then
  echo "CACHED $module"
  [[ -f $log ]] && cat "$log"
  exit 0
fi

cat > "$source" <<EOF
import Frontier14Machine11
namespace Lemora.PureS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f14BacklogMachine11Root${row} : ∀ y z, f14BacklogMachine11HeadRel
    (f14BacklogMachine11Op (f14BacklogMachine11Op
      (f14BacklogMachine11Op 0 (${row} : Fin 49)) y) z)
    (f14BacklogMachine11Op (f14BacklogMachine11Op (${row} : Fin 49) z)
      (f14BacklogMachine11Op y z)) := by
  intro y z
  fin_cases y
  all_goals fin_cases z
  all_goals decide
#print axioms f14BacklogMachine11Root${row}
end Lemora.PureS
EOF

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
printf '%s' "$key" > "$cache_key"

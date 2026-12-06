#!/usr/bin/env bash
set -euo pipefail

row=${1:?usage: compile-machine12-root-row.sh ROW}
if [[ ! $row =~ ^[0-9]+$ ]] || (( row >= 36 )); then
  echo "row must be an integer in [0,35]" >&2
  exit 2
fi
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
cd "$fc"
module="Frontier14Machine12Root${row}"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
key="machine12-root-v1 fixed-s0=0 row=$row states=36 lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  cat "$log"
  exit 0
fi

cat > "$source" <<EOF
import Frontier14Machine12Data
namespace Lemora.PureS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f14BacklogMachine12Root${row} : ∀ y z, f14BacklogMachine12HeadRel
    (f14BacklogMachine12Op (f14BacklogMachine12Op
      (f14BacklogMachine12Op 0 (${row} : Fin 36)) y) z)
    (f14BacklogMachine12Op (f14BacklogMachine12Op (${row} : Fin 36) z)
      (f14BacklogMachine12Op y z)) := by
  intro y z
  fin_cases y
  all_goals fin_cases z
  all_goals decide
#print axioms f14BacklogMachine12Root${row}
end Lemora.PureS
EOF

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
grep -Fq "f14BacklogMachine12Root${row}'" "$log"
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
  echo "proof or axiom audit failure in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

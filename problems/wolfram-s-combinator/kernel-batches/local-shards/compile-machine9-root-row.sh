#!/usr/bin/env bash
set -euo pipefail

# One first-state slice of the 40^3 root certificate; safe to rerun from cache.
row=${1:?usage: compile-machine9-root-row.sh ROW}
if [[ ! $row =~ ^[0-9]+$ ]] || (( row >= 40 )); then
  echo "row must be an integer in [0,39]" >&2
  exit 2
fi
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
cd "$fc"
module="Frontier14Machine9Root${row}"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
key="machine9-root-v1 fixed-s0=0 row=$row states=40 lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  cat "$log"
  exit 0
fi

cat > "$source" <<EOF
import Frontier14Machine9Data
namespace Lemora.PureS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f14BacklogMachine9Root${row} : ∀ y z, f14BacklogMachine9HeadRel
    (f14BacklogMachine9Op (f14BacklogMachine9Op
      (f14BacklogMachine9Op 0 (${row} : Fin 40)) y) z)
    (f14BacklogMachine9Op (f14BacklogMachine9Op (${row} : Fin 40) z)
      (f14BacklogMachine9Op y z)) := by
  intro y z
  fin_cases y
  all_goals fin_cases z
  all_goals decide
#print axioms f14BacklogMachine9Root${row}
end Lemora.PureS
EOF

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
grep -Fq "f14BacklogMachine9Root${row}'" "$log"
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
  echo "proof or axiom audit failure in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

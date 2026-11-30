#!/usr/bin/env bash
set -euo pipefail
case_id="${1:?case id required}"
[[ "$case_id" == 74 || "$case_id" == 75 ]]
root="$(git rev-parse --show-toplevel)"
src="$root/problems/wolfram-s-combinator/compact-witnesses"
mod="$root/.workspace/compact-modules"
mkdir -p "$mod"
{
  printf 'import CompactFinal\nnamespace Lemora.PureS\n'
  cat "$src/Case${case_id}Graph.lean.txt" "$src/Case${case_id}Rows.lean.txt"
  printf '\nnamespace CompactParallel\n'
  if [[ "$case_id" == 74 ]]; then
    printf '%s\n' \
      'def case74RowCheck (i : Nat) : Bool := rowCheck case74Graph case74Proofs 20461 i' \
      'def case74LabelCheck (i : Nat) : Bool := labelCheck witnessMachine case74Graph case74Label i'
  else
    printf '%s\n' \
      'def case75RowCheck (i : Nat) : Bool := rowCheck case75Graph case75Proofs 16438 i' \
      'def case75LabelCheck (i : Nat) : Bool := labelCheck witnessMachine case75Graph case75Label i'
  fi
  printf '\nend CompactParallel\nend Lemora.PureS\n'
} > "$mod/CompactCase${case_id}Data.lean"
export ELAN_HOME="$root/.workspace/elan"
export PATH="$(dirname "$(command -v elan)"):$PATH"
export MOD_DIR="$mod" MOD_NAME="CompactCase${case_id}Data"
cd "$root/.workspace/formal-conjectures"
SECONDS=0
lake env bash -c 'set -euo pipefail; export LEAN_PATH="$MOD_DIR:${LEAN_PATH:-}"; cd "$MOD_DIR"; lean --root="$MOD_DIR" -o "$MOD_NAME.olean" "$MOD_NAME.lean"' | tee "$mod/$MOD_NAME.log"
echo "MODULE_LEAN_SECONDS=$SECONDS" | tee -a "$mod/$MOD_NAME.log"
test -s "$mod/$MOD_NAME.olean"
if grep -E 'sorryAx|Lean.ofReduceBool|trustCompiler' "$mod/$MOD_NAME.log"; then exit 1; fi

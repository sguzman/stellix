#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
src="$root/problems/wolfram-s-combinator/kernel-batches/compact-modules/"
mod="$root/.workspace/compact-modules"
export ELAN_HOME="$root/.workspace/elan"
export PATH="$(dirname "$(command -v elan)"):$PATH"
export MOD_DIR="$mod"
{
  printf 'import CompactFinal\nnamespace Lemora.PureS\n'
  cat "$src/Case74Graph.lean.txt" "$src/Case74Rows.lean.txt"
  printf '\nend Lemora.PureS\n'
} > "$mod/CompactLargeData.lean"
cp "$src/CompactLargePilot.lean.txt" "$mod/CompactLargePilot.lean"
cd "$root/.workspace/formal-conjectures"
for name in CompactLargeData CompactLargePilot; do
  export MOD_NAME="$name"
  SECONDS=0
  lake env bash -c 'set -euo pipefail; export LEAN_PATH="$MOD_DIR:${LEAN_PATH:-}"; cd "$MOD_DIR"; lean --root="$MOD_DIR" -o "$MOD_NAME.olean" "$MOD_NAME.lean"' | tee "$mod/$name.log"
  echo "MODULE_LEAN_SECONDS=$SECONDS" | tee -a "$mod/$name.log"
  test -s "$mod/$name.olean"
  if grep -E 'sorryAx|Lean.ofReduceBool|trustCompiler' "$mod/$name.log"; then exit 1; fi
done
for name in case74RowCheck0 case74RowCheck123 case74LabelCheck0 case74LabelCheck159; do
  grep -Fq "'Lemora.PureS.CompactParallel.$name'" "$mod/CompactLargePilot.log"
done

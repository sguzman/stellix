#!/usr/bin/env bash
set -euo pipefail
name="${1:?module required}"
[[ "$name" =~ ^Compact[A-Za-z0-9]+$ ]]
root="$(git rev-parse --show-toplevel)"
src="$root/problems/wolfram-s-combinator/kernel-batches/compact-modules/"
mod="$root/.workspace/compact-modules"
mkdir -p "$mod"
cp "$src/$name.lean.txt" "$mod/$name.lean"
export ELAN_HOME="$root/.workspace/elan"
export PATH="$(dirname "$(command -v elan)"):$PATH"
export MOD_DIR="$mod" MOD_NAME="$name"
cd "$root/.workspace/formal-conjectures"
SECONDS=0
lake env bash -c 'set -euo pipefail; export LEAN_PATH="$MOD_DIR:${LEAN_PATH:-}"; cd "$MOD_DIR"; lean --root="$MOD_DIR" -o "$MOD_NAME.olean" "$MOD_NAME.lean"' | tee "$mod/$name.log"
echo "MODULE_LEAN_SECONDS=$SECONDS" | tee -a "$mod/$name.log"
test -s "$mod/$name.olean"
# Audit the exact print declarations present in the module; reject forbidden axioms.
while IFS= read -r decl; do
  grep -Fq "'Lemora.PureS.$decl'" "$mod/$name.log" || grep -Fq "'Lemora.PureS.CompactParallel.$decl'" "$mod/$name.log"
done < <(awk '/^#print axioms / {print $3}' "$mod/$name.lean")
if grep -E 'sorryAx|Lean.ofReduceBool|trustCompiler' "$mod/$name.log"; then exit 1; fi

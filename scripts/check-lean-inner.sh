#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
dossier="$root/problems/wolfram-s-combinator"
out="$root/.stellix/lean"
mkdir -p "$out"
export ELAN_HOME="$root/.workspace/elan"
export PATH="$(dirname "$(command -v elan)"):$PATH"
fc="$root/.workspace/formal-conjectures"
cd "$fc"
toolchain="$(cat lean-toolchain)"
base_path="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$out:$base_path"
for mod in "$@"; do
  mod="${mod%.lean}"
  [[ "$mod" =~ ^[A-Za-z][A-Za-z0-9_]*$ && -f "$dossier/$mod.lean" ]] || { echo "Invalid module: $mod" >&2; exit 1; }
  # Rebuild requested modules, never silently reuse a stale olean.
  rm -f "$out/$mod.olean"
  elan run "$toolchain" lean --root="$dossier" -o "$out/$mod.olean" "$dossier/$mod.lean" 2>&1 | tee "$out/$mod.log"
  if grep -E 'sorryAx|Lean.ofReduceBool|trustCompiler|declaration uses .sorry.' "$out/$mod.log"; then exit 1; fi
  [[ -f "$out/$mod.olean" ]] || exit 1
  echo "Compiled $mod; inspect exact theorem axiom lines in $out/$mod.log"
done

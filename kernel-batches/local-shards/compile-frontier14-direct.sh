#!/usr/bin/env bash
set -euo pipefail

root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
source_commit=6489f3b80af33eba988dd21340622d78145f78c6
source_path=problems/wolfram-s-combinator/kernel-batches/Proofs.lean.txt
target="${1:-}"
if [[ ! "$target" =~ ^f14Direct([0-9]|[1-3][0-9]|4[0-3])$ ]]; then
  printf 'usage: %s f14DirectN (N=0..43)\n' "$0" >&2
  exit 2
fi

cd "$fc"
module="Frontier14Direct${target#f14Direct}"
source="$module.lean"
output="$module.olean"
log="$module.log"
keyfile="$module.cache-key"

history="$module.history.txt"
git -C "$root" show "$source_commit:$source_path" > "$history"
awk -v target="$target" \
  'index($0, "def " target "Table ") == 1 {copy=1} copy {print} copy && $0 == "#print axioms " target "_protected" {exit}' \
  "$history" > "$module.body"
if ! grep -q "#print axioms ${target}_Certificate" "$module.body" &&
   ! grep -q "#print axioms ${target}Certificate" "$module.body"; then
  printf 'historical source block not found for %s\n' "$target" >&2
  exit 1
fi
{
  printf 'import Frontier14Core\nnamespace Lemora.PureS\n'
  cat "$module.body"
  printf 'end Lemora.PureS\n'
} > "$source"
source_fingerprint="$(sha256sum "$source" | cut -d ' ' -f 1)"
input_fingerprint="$(sha256sum Frontier14Core.olean "$module.body" | sha256sum | cut -d ' ' -f 1)"
key="frontier14-direct-v1 commit=$source_commit target=$target input=$input_fingerprint source=$source_fingerprint lean=leanprover/lean4:v4.33.1"
if [[ -s "$output" && -s "$keyfile" && "$(cat "$keyfile")" == "$key" ]]; then
  printf 'CACHED %s\n' "$module"
  cat "$log"
  exit 0
fi

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
grep -Fq "Lemora.PureS.${target}_protected'" "$log"
grep -Fq "Lemora.PureS.${target}Certificate'" "$log"
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
  printf 'proof or axiom audit failure in %s\n' "$log" >&2
  exit 1
fi
printf '%s' "$key" > "$keyfile"

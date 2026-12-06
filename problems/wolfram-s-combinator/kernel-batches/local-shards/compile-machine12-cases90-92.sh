#!/usr/bin/env bash
set -euo pipefail

root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
draft="$root/problems/wolfram-s-combinator/Frontier14BacklogDraft.lean.txt"
foundation="$root/problems/wolfram-s-combinator/Foundation.lean"
cd "$fc"

module="Frontier14Machine12Cases90And92"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Machine12Root.olean "$draft" "$foundation" | sha256sum | cut -d ' ' -f 1)
key="machine12-cases90-92-v2 root-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  cat "$log"
  exit 0
fi

{
  echo 'import Frontier14Machine12Root'
  echo 'namespace Lemora.PureS'
  sed -n '/^\/-- Contract all redexes of the source in one parallel development\./,$p' "$foundation" |
    sed '/^theorem t14_seed_protected/,$d'
  echo '#print axioms permanently_protected_predecessor'
  awk '/^-- MACHINE 12: Comp\(D4\)$/{machine=1} machine && /^set_option maxRecDepth 100000 in$/{copy=1} copy{print} copy && /^#print axioms f14BacklogCase92_protected$/{exit}' "$draft" |
    sed 's/^  root := by decide$/  root := f14BacklogMachine12Root/'
  echo 'end Lemora.PureS'
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
for theorem in \
  f14BacklogMachine12Certificate \
  f14BacklogCase90_entry f14BacklogCase90_protected \
  f14BacklogCase92_entry f14BacklogCase92_protected; do
  grep -Fq "Lemora.PureS.$theorem'" "$log"
done
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
  echo "proof or axiom audit failure in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

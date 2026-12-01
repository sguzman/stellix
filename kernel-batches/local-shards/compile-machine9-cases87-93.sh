#!/usr/bin/env bash
set -euo pipefail

# Compile the exact Machine9 protections in one cached Lean module.
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
draft="$root/problems/wolfram-s-combinator/Frontier14BacklogDraft.lean.txt"
foundation="$root/problems/wolfram-s-combinator/Foundation.lean"
cd "$fc"

module="Frontier14Machine9Cases87And93"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Machine9Root.olean "$draft" "$foundation" | sha256sum | cut -d ' ' -f 1)
key="machine9-cases87-93-v2 root-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  cat "$log"
  exit 0
fi

{
  echo 'import Frontier14Machine9Root'
  echo 'namespace Lemora.PureS'
  sed -n '/^\/-- Contract all redexes of the source in one parallel development\./,$p' "$foundation" |
    sed '/^theorem t14_seed_protected/,$d'
  echo '#print axioms permanently_protected_predecessor'
  awk '/^-- MACHINE 9: Comp\(D1\)$/{machine=1} machine && /^set_option maxRecDepth 100000 in$/{copy=1} copy{print} copy && /^#print axioms f14BacklogCase93_protected$/{exit}' "$draft" |
    sed 's/^  root := by decide$/  root := f14BacklogMachine9Root/'
  echo 'end Lemora.PureS'
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
for theorem in \
  f14BacklogMachine9Certificate \
  f14BacklogCase87_entry f14BacklogCase87_protected \
  f14BacklogCase93_entry f14BacklogCase93_protected; do
  grep -Fq "Lemora.PureS.$theorem'" "$log"
done
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
  echo "proof or axiom audit failure in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

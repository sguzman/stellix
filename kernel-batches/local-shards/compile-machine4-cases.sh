#!/usr/bin/env bash
set -euo pipefail

# Run inside the pinned Formal Conjectures Lake environment. One 22-state
# certificate covers all fourteen residuals in manifest group 21.
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
draft="$root/problems/wolfram-s-combinator/Frontier14BacklogDraft.lean.txt"
foundation="$root/problems/wolfram-s-combinator/Foundation.lean"
cd "$fc"

module="Frontier14Machine4Cases"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Core.olean "$draft" "$foundation" | sha256sum | cut -d ' ' -f 1)
key="machine4-cases-v1 inputs-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  cat "$log"
  exit 0
fi

{
  echo 'import Frontier14Core'
  echo 'namespace Lemora.PureS'
  sed -n '/^\/-- Contract all redexes of the source in one parallel development\./,$p' "$foundation" |
    sed '/^theorem t14_seed_protected/,$d'
  echo '#print axioms permanently_protected_predecessor'
  sed -n '/^-- MACHINE 4: D4$/,/^#print axioms f14BacklogCase83_protected$/p' "$draft"
  echo 'end Lemora.PureS'
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
for theorem in \
  f14BacklogMachine4Certificate \
  f14BacklogCase4_entry f14BacklogCase4_protected \
  f14BacklogCase6_entry f14BacklogCase6_protected \
  f14BacklogCase21_entry f14BacklogCase21_protected \
  f14BacklogCase23_entry f14BacklogCase23_protected \
  f14BacklogCase30_entry f14BacklogCase30_protected \
  f14BacklogCase32_entry f14BacklogCase32_protected \
  f14BacklogCase39_entry f14BacklogCase39_protected \
  f14BacklogCase41_entry f14BacklogCase41_protected \
  f14BacklogCase48_entry f14BacklogCase48_protected \
  f14BacklogCase50_entry f14BacklogCase50_protected \
  f14BacklogCase57_entry f14BacklogCase57_protected \
  f14BacklogCase59_entry f14BacklogCase59_protected \
  f14BacklogCase81_entry f14BacklogCase81_protected \
  f14BacklogCase83_entry f14BacklogCase83_protected; do
  grep -Fq "Lemora.PureS.$theorem'" "$log"
done
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
  echo "proof or axiom audit failure in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

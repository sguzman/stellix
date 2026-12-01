#!/usr/bin/env bash
set -euo pipefail
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
draft="$root/problems/wolfram-s-combinator/Frontier14BacklogDraft.lean.txt"
foundation="$root/problems/wolfram-s-combinator/Foundation.lean"
cd "$fc"
module="Frontier14Machine15Cases96To99"
source="$module.lean"; output="$module.olean"; log="$module.log"; cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Machine15Root.olean "$draft" "$foundation" | sha256sum | cut -d ' ' -f 1)
key="machine15-cases96-99-v1 root-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"
if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] && [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then echo "CACHED $module"; cat "$log"; exit 0; fi
{
  echo 'import Frontier14Machine15Root'
  echo 'namespace Lemora.PureS'
  sed -n '/^\/-- Contract all redexes of the source in one parallel development\./,$p' "$foundation" | sed '/^theorem t14_seed_protected/,$d'
  echo '#print axioms permanently_protected_predecessor'
  awk '/^-- MACHINE 15: Comp\(D10\)$/{machine=1} machine && /^set_option maxRecDepth 100000 in$/{copy=1} copy{print} copy && /^#print axioms f14BacklogCase99_protected$/{exit}' "$draft" | sed 's/^  root := by decide$/  root := f14BacklogMachine15Root/'
  echo 'end Lemora.PureS'
} > "$source"
LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
for theorem in f14BacklogMachine15Certificate \
  f14BacklogCase96_entry f14BacklogCase96_protected \
  f14BacklogCase97_entry f14BacklogCase97_protected \
  f14BacklogCase98_entry f14BacklogCase98_protected \
  f14BacklogCase99_entry f14BacklogCase99_protected; do grep -Fq "Lemora.PureS.$theorem'" "$log"; done
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then echo "proof or axiom audit failure in $log" >&2; exit 1; fi
printf '%s' "$key" > "$cache_key"

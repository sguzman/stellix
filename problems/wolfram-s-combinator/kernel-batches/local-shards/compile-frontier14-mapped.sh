#!/usr/bin/env bash
set -euo pipefail

root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
foundation="$root/problems/wolfram-s-combinator/Foundation.lean"
script_path="$(realpath "$0")"
script_fingerprint="$(sha256sum "$script_path" | cut -d ' ' -f 1)"
case "${1:-}" in
  f14Prefix61|f14Prefix62|f14Prefix63)
    target="$1"
    module="Frontier14Mapped${target#f14}"
    draft="$root/problems/wolfram-s-combinator/Frontier14PrefixDraft.lean.txt"
    ;;
  f14Suffix44|f14Suffix45|f14Suffix46|f14Suffix47|f14Suffix48|f14Suffix49|f14Suffix50)
    target="$1"
    module="Frontier14Mapped${target#f14}"
    draft="$root/problems/wolfram-s-combinator/Frontier14SuffixDraft.lean.txt"
    ;;
  *)
    printf 'usage: %s {f14Prefix61|f14Prefix62|f14Prefix63|f14Suffix44..f14Suffix50}\n' "$0" >&2
    exit 2
    ;;
esac

cd "$fc"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint="$(sha256sum Frontier14Core.olean "$draft" "$foundation" | sha256sum | cut -d ' ' -f 1)"
key="frontier14-mapped-v3 target=$target input-sha256=$input_fingerprint script-sha256=$script_fingerprint lean=leanprover/lean4:v4.33.1"
if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
    [[ "$(cat "$cache_key")" == "$key" ]]; then
  printf 'CACHED %s\n' "$module"
  cat "$log"
  exit 0
fi

{
  printf 'import Frontier14Core\nnamespace Lemora.PureS\n'
  sed -n '/^\/-- Contract all redexes of the source in one parallel development\./,$p' "$foundation" |
    sed '/^theorem t14_seed_protected/,$d'
  printf '#print axioms permanently_protected_predecessor\n'
  awk -v target="$target" \
    'index($0, "def " target "Table ") == 1 {copy=1} copy {print} copy && $0 == "#print axioms " target "_protected" {exit}' \
    "$draft"
  printf 'end Lemora.PureS\n'
} > "$source"

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
grep -Fq "Lemora.PureS.permanently_protected_predecessor'" "$log"
grep -Fq "Lemora.PureS.${target}_entry'" "$log"
grep -Fq "Lemora.PureS.${target}_protected'" "$log"
grep -Fq "Lemora.PureS.${target}Certificate'" "$log"
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
  printf 'proof or axiom audit failure in %s\n' "$log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

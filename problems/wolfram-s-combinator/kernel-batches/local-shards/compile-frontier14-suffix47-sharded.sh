#!/usr/bin/env bash
set -euo pipefail

root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
draft="$root/problems/wolfram-s-combinator/Frontier14SuffixDraft.lean.txt"
foundation="$root/problems/wolfram-s-combinator/Foundation.lean"
target=f14Suffix47
n=38
row_max="${1:-37}"
if [[ ! "$row_max" =~ ^[0-9]+$ ]] || ((row_max >= n)); then
  printf 'usage: %s [last-row-index 0..37]\n' "$0" >&2
  exit 2
fi

cd "$fc"

compile_cached() {
  local module="$1" fingerprint="$2"
  local source="$module.lean" output="$module.olean" log="$module.log" keyfile="$module.cache-key"
  local generated_fingerprint key prior_key
  generated_fingerprint="$(sha256sum "$source" | cut -d ' ' -f 1)"
  key="frontier14-suffix47-sharded-v3 input-sha256=$fingerprint module-sha256=$generated_fingerprint lean=leanprover/lean4:v4.33.1"
  if [[ -s "$output" && -s "$source" && -s "$keyfile" ]]; then
    prior_key="$(cat "$keyfile")"
    if [[ "$prior_key" == "$key" ]]; then
      printf 'CACHED %s\n' "$module"
      return
    fi
    if [[ "$prior_key" == "frontier14-suffix47-sharded-v2 source-sha256=$fingerprint script-sha256=f03b681dd4f09fa7cd2e798c9dcf0754511c676ee72f6e30cd8d2b2b7d716ab3 lean=leanprover/lean4:v4.33.1" ]]; then
      printf '%s' "$key" > "$keyfile"
      printf 'REKEYED %s from verified source and input fingerprints\n' "$module"
      return
    fi
  fi
  LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
  cat "$log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then
    printf 'proof or axiom audit failure in %s\n' "$log" >&2
    return 1
  fi
  printf '%s' "$key" > "$keyfile"
}

data=Frontier14MappedSuffix47Data
data_fingerprint="$(sha256sum Frontier14Core.olean "$draft" | sha256sum | cut -d ' ' -f 1)"
{
  printf 'import Frontier14Core\nnamespace Lemora.PureS\n'
  awk -v target="$target" \
    'index($0, "def " target "Table ") == 1 {copy=1} copy && /^set_option maxRecDepth/ {exit} copy {print}' \
    "$draft"
  printf 'end Lemora.PureS\n'
} > "$data.lean"
compile_cached "$data" "$data_fingerprint"

fields=(root headLeft argEarlier argLast badLeft headClosed argClosed)
for ((i=0; i<=row_max; i++)); do
  printf -v row '%02d' "$i"
  module="Frontier14MappedSuffix47Row$row"
  fingerprint="$(sha256sum "$data.olean" "$draft" | sha256sum | cut -d ' ' -f 1)"
  {
    printf 'import %s\nnamespace Lemora.PureS\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n' "$data"
    cat <<EOF
theorem f14Suffix47RootRow$row : ∀ y z : Fin 38,
    f14Suffix47HeadRel (f14Suffix47Op (f14Suffix47Op (f14Suffix47Op 0 ($i : Fin 38)) y) z)
      (f14Suffix47Op (f14Suffix47Op ($i : Fin 38) z) (f14Suffix47Op y z)) := by decide
#print axioms f14Suffix47RootRow$row
theorem f14Suffix47HeadLeftRow$row : ∀ b r : Fin 38,
    f14Suffix47HeadRel ($i : Fin 38) b →
      f14Suffix47HeadRel (f14Suffix47Op ($i : Fin 38) r) (f14Suffix47Op b r) := by decide
#print axioms f14Suffix47HeadLeftRow$row
theorem f14Suffix47ArgEarlierRow$row : ∀ a r : Fin 38,
    f14Suffix47ArgRel ($i : Fin 38) a →
      f14Suffix47ArgRel (f14Suffix47Op ($i : Fin 38) r) a := by decide
#print axioms f14Suffix47ArgEarlierRow$row
theorem f14Suffix47ArgLastRow$row : ∀ r : Fin 38,
    f14Suffix47ArgRel (f14Suffix47Op ($i : Fin 38) r) r := by decide
#print axioms f14Suffix47ArgLastRow$row
theorem f14Suffix47BadLeftRow$row : ∀ r : Fin 38,
    f14Suffix47Bad ($i : Fin 38) → f14Suffix47Bad (f14Suffix47Op ($i : Fin 38) r) := by decide
#print axioms f14Suffix47BadLeftRow$row
theorem f14Suffix47HeadClosedRow$row : ∀ b : Fin 38,
    f14Suffix47HeadRel ($i : Fin 38) b →
      f14Suffix47Accept ($i : Fin 38) → f14Suffix47Accept b := by decide
#print axioms f14Suffix47HeadClosedRow$row
theorem f14Suffix47ArgClosedRow$row : ∀ b : Fin 38,
    f14Suffix47ArgRel ($i : Fin 38) b →
      f14Suffix47Accept ($i : Fin 38) → f14Suffix47Accept b := by decide
#print axioms f14Suffix47ArgClosedRow$row
end Lemora.PureS
EOF
  } > "$module.lean"
  for field in "${fields[@]}"; do
    grep -Fq "#print axioms f14Suffix47${field^}Row$row" "$module.lean"
  done
  compile_cached "$module" "$fingerprint"
done
if ((row_max < n - 1)); then
  printf 'ROWS_CACHED through %02d; rerun without arguments to assemble the certificate\n' "$row_max"
  exit 0
fi

base=Frontier14MappedSuffix47BaseFields
base_fingerprint="$(sha256sum "$data.olean" "$draft" | sha256sum | cut -d ' ' -f 1)"
{
  printf 'import %s\nnamespace Lemora.PureS\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n' "$data"
  cat <<'EOF'
theorem f14Suffix47Applied : ∀ r : Fin 38, f14Suffix47Bad (f14Suffix47Op 1 r) := by decide
#print axioms f14Suffix47Applied
theorem f14Suffix47Disjoint : ∀ a : Fin 38, f14Suffix47Accept a → ¬ f14Suffix47Bad a := by decide
#print axioms f14Suffix47Disjoint
end Lemora.PureS
EOF
} > "$base.lean"
compile_cached "$base" "$base_fingerprint"

assembled=Frontier14MappedSuffix47Rows
{
  printf 'import %s\nimport %s\n' "$data" "$base"
  for ((i=0; i<n; i++)); do printf -v row '%02d' "$i"; printf 'import Frontier14MappedSuffix47Row%s\n' "$row"; done
  printf 'namespace Lemora.PureS\nset_option maxHeartbeats 0\n'
  for field in root headLeft argEarlier argLast badLeft headClosed argClosed; do
    case "$field" in
      root) vars='(x y z : Fin 38)'; type='f14Suffix47HeadRel (f14Suffix47Op (f14Suffix47Op (f14Suffix47Op 0 x) y) z) (f14Suffix47Op (f14Suffix47Op x z) (f14Suffix47Op y z))'; binders='x y z'; args='y z' ;;
      headLeft) vars='(a b r : Fin 38)'; type='f14Suffix47HeadRel a b → f14Suffix47HeadRel (f14Suffix47Op a r) (f14Suffix47Op b r)'; binders='a b r'; args='b r' ;;
      argEarlier) vars='(l a r : Fin 38)'; type='f14Suffix47ArgRel l a → f14Suffix47ArgRel (f14Suffix47Op l r) a'; binders='l a r'; args='a r' ;;
      argLast) vars='(l r : Fin 38)'; type='f14Suffix47ArgRel (f14Suffix47Op l r) r'; binders='l r'; args='r' ;;
      badLeft) vars='(l r : Fin 38)'; type='f14Suffix47Bad l → f14Suffix47Bad (f14Suffix47Op l r)'; binders='l r'; args='r' ;;
      headClosed) vars='(a b : Fin 38)'; type='f14Suffix47HeadRel a b → f14Suffix47Accept a → f14Suffix47Accept b'; binders='a b'; args='b' ;;
      argClosed) vars='(a b : Fin 38)'; type='f14Suffix47ArgRel a b → f14Suffix47Accept a → f14Suffix47Accept b'; binders='a b'; args='b' ;;
    esac
    printf 'theorem f14Suffix47_%s %s : %s := by\n' "$field" "$vars" "$type"
    printf '  fin_cases %s\n' "${binders%% *}"
    for ((i=0; i<n; i++)); do
      printf -v row '%02d' "$i"
      # `fin_cases` names numeral branches with quoted identifiers, e.g. `«0»`.
      printf '  case «%d» => exact f14Suffix47%sRow%s %s\n' "$i" "${field^}" "$row" "$args"
    done
    printf '#print axioms f14Suffix47_%s\n' "$field"
  done
  printf 'end Lemora.PureS\n'
} > "$assembled.lean"
rows_fingerprint="$(sha256sum Frontier14MappedSuffix47Row*.olean "$base.olean" | sha256sum | cut -d ' ' -f 1)"
compile_cached "$assembled" "$rows_fingerprint"

final=Frontier14MappedSuffix47
final_fingerprint="$(sha256sum "$assembled.olean" "$draft" "$foundation" | sha256sum | cut -d ' ' -f 1)"
{
  printf 'import %s\nnamespace Lemora.PureS\n' "$assembled"
  sed -n '/^\/-- Contract all redexes of the source in one parallel development\./,$p' "$foundation" |
    sed '/^theorem t14_seed_protected/,$d'
  printf '#print axioms permanently_protected_predecessor\n'
  cat <<'EOF'
def f14Suffix47Certificate : ObservationCertificate (Fin 38) where
  s0 := 0
  h0 := 1
  op := f14Suffix47Op
  headRel := f14Suffix47HeadRel
  argRel := f14Suffix47ArgRel
  bad := f14Suffix47Bad
  accept := f14Suffix47Accept
  root := f14Suffix47_root
  headLeft := f14Suffix47_headLeft
  argLast := f14Suffix47_argLast
  argEarlier := f14Suffix47_argEarlier
  applied := f14Suffix47Applied
  badLeft := f14Suffix47_badLeft
  headClosed := f14Suffix47_headClosed
  argClosed := f14Suffix47_argClosed
  disjoint := f14Suffix47Disjoint
EOF
  awk -v target="$target" \
    'index($0, "def " target "Input ") == 1 {copy=1} copy {print} copy && $0 == "#print axioms " target "_protected" {exit}' \
    "$draft"
  printf 'end Lemora.PureS\n'
} > "$final.lean"
compile_cached "$final" "$final_fingerprint"

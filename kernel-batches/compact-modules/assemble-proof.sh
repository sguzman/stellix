#!/usr/bin/env bash
set -euo pipefail
case_id="${1:?case id required}"
[[ "$case_id" == 74 || "$case_id" == 75 ]]
root="$(git rev-parse --show-toplevel)"
src="$root/problems/wolfram-s-combinator/compact-witnesses"
mod="$root/.workspace/compact-modules"
draft="$src/Case${case_id}Proof.lean.txt"
if [[ "$case_id" == 74 ]]; then groups=71; first=0
else groups=58; first=0; fi
name="CompactCase${case_id}Proof"
{
  printf 'import CompactCase%sData\n' "$case_id"
  for ((g=first; g<groups; g++)); do printf 'import CompactCase%sChecks%02d\n' "$case_id" "$g"; done
  printf 'namespace Lemora.PureS\n'
  awk -v p="case${case_id}" '
    /^def case[0-9]+(RowCheck|LabelCheck) \(/ { next }
    /^set_option maxRecDepth 100000 in$/ { pending=$0 ORS; next }
    pending != "" && /^set_option maxHeartbeats 0 in$/ { pending=pending $0 ORS; next }
    pending != "" && $0 ~ "^theorem " p "(RowCheck|LabelCheck)[0-9]+ :" { pending=""; skipping_print=1; next }
    pending != "" { printf "%s", pending; pending="" }
    skipping_print && /^#print axioms / { skipping_print=0; next }
    $0 ~ "^theorem " p "(RowChecks|LabelChecks) :" { skipping_aggregate=1; next }
    skipping_aggregate && $0 ~ "^theorem " p "_protected :" { skipping_aggregate=0 }
    skipping_aggregate { next }
    { print }
  ' "$draft"
  if [[ "$case_id" == 74 ]]; then row_count=15826; row_blocks=124; label_count=20461; label_blocks=160
  else row_count=12603; row_blocks=99; label_count=16438; label_blocks=129; fi
  emit_aggregate() {
    local family="$1" count="$2" blocks="$3"
    local fn="case${case_id}${family}Check"
    local chunks=$(((blocks + 15) / 16))
    printf '\n'
    for ((q=0; q<chunks; q++)); do
      local start=$((q * 16)) size=16
      (( start + size <= blocks )) || size=$((blocks - start))
      printf 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem case%s%sChecksChunk%d (r : Nat) (hr : r < %d) : checkBlock128 %s %d (%d * 16 + r) = true := by\n  interval_cases r\n' "$case_id" "$family" "$q" "$size" "$fn" "$count" "$q"
      for ((r=0; r<size; r++)); do printf '  · exact case%s%sCheck%d\n' "$case_id" "$family" "$((start + r))"; done
    done
    printf 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem case%s%sChecks : ∀ i, i < %d → %s i = true := by\n  apply checkBlocks128_sound\n  intro k hk\n  let q := k / 16\n  let r := k %% 16\n  have hqr : k = 16 * q + r := by dsimp [q, r]; omega\n  have hq : q < %d := by dsimp [q]; omega\n  interval_cases q\n' "$case_id" "$family" "$count" "$fn" "$chunks"
    for ((q=0; q<chunks; q++)); do
      local size=16
      (( q * 16 + size <= blocks )) || size=$((blocks - q * 16))
      printf '  · rw [hqr]\n    exact case%s%sChecksChunk%d r (by omega)\n' "$case_id" "$family" "$q"
    done
  }
  emit_aggregate Row "$row_count" "$row_blocks"
  emit_aggregate Label "$label_count" "$label_blocks"
  printf '\nend Lemora.PureS\n'
} > "$mod/$name.lean"
cp "$mod/$name.lean" "$root/problems/wolfram-s-combinator/kernel-batches/compact-modules/$name.lean.txt"
bash "$root/problems/wolfram-s-combinator/kernel-batches/compact-modules/compile.sh" "$name"

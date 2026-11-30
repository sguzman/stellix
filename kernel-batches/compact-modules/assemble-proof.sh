#!/usr/bin/env bash
set -euo pipefail
case_id="${1:?case id required}"
[[ "$case_id" == 74 || "$case_id" == 75 ]]
root="$(git rev-parse --show-toplevel)"
src="$root/problems/wolfram-s-combinator/compact-witnesses"
mod="$root/.workspace/compact-modules"
draft="$src/Case${case_id}Proof.lean.txt"
mkdir -p "$mod"
name="CompactCase${case_id}Proof"
if [[ "$case_id" == 74 ]]; then
  groups=71; row_count=15826; row_blocks=124; label_count=20461; label_blocks=160; node_count=20461
else
  groups=58; row_count=12603; row_blocks=99; label_count=16438; label_blocks=129; node_count=16438
fi

emit_aggregate() {
  local family="$1" count="$2" blocks="$3"
  local fn="case${case_id}${family}Check"
  local chunks=$(((blocks + 15) / 16))
  for ((q=0; q<chunks; q++)); do
    local start=$((q * 16)) size=16
    (( start + size <= blocks )) || size=$((blocks - start))
    printf 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
    printf 'theorem case%s%sChecksChunk%d (r : Nat) (hr : r < %d) : checkBlock128 %s %d (%d * 16 + r) = true := by\n  interval_cases r\n' "$case_id" "$family" "$q" "$size" "$fn" "$count" "$q"
    for ((r=0; r<size; r++)); do printf '  · exact case%s%sCheck%d\n' "$case_id" "$family" "$((start + r))"; done
  done
  local chunks=$(((blocks + 15) / 16))
  printf 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem case%s%sChecks : ∀ i, i < %d → %s i = true := by\n  apply checkBlocks128_sound\n  intro k hk\n  have hblocks : k < %d := by simpa using hk\n  let q := k / 16\n  let r := k %% 16\n  have hqr : k = 16 * q + r := by dsimp [q, r]; omega\n  have hq : q < %d := by dsimp [q]; omega\n  interval_cases q\n' "$case_id" "$family" "$count" "$fn" "$blocks" "$chunks"
  for ((q=0; q<chunks; q++)); do
    local size=16
    (( q * 16 + size <= blocks )) || size=$((blocks - q * 16))
    printf '  · rw [hqr]\n    exact case%s%sChecksChunk%d r (by omega)\n' "$case_id" "$family" "$q"
  done
  printf '#print axioms case%s%sChecks\n' "$case_id" "$family"
}

emit_aggregate Row "$row_count" "$row_blocks" > "$mod/$name.aggregates"
emit_aggregate Label "$label_count" "$label_blocks" >> "$mod/$name.aggregates"

awk -v p="case${case_id}" -v row_count="$row_count" -v node_count="$node_count" '
  /^def case[0-9]+(RowCheck|LabelCheck) \(/ { next }
  /^set_option maxRecDepth 100000 in$/ { pending=$0 ORS; next }
  pending != "" && /^set_option maxHeartbeats 0 in$/ { pending=pending $0 ORS; next }
  pending != "" && $0 ~ "^theorem " p "(RowCheck|LabelCheck)[0-9]+ :" { pending=""; next }
  skipping_aggregate && $0 ~ "^theorem " p "_protected :" {
    pending=""
    skipping_aggregate=0
    print "-- FRONTIER_PROTECTION_OPTIONS"
    print
    printf "  have rowOK : ∀ i, i < %d → rowCheck %sGraph %sProofs %d i = true := %sRowChecks\n", row_count, p, p, node_count, p
    printf "  have labelOK : ∀ i, i < %d → labelCheck witnessMachine %sGraph %sLabel i = true := %sLabelChecks\n", node_count, p, p, p
    next
  }
  pending != "" { printf "%s", pending; pending="" }
  $0 ~ "^#print axioms (CompactParallel\\.)?" p "(RowCheck|LabelCheck)[0-9]+$" { next }
  $0 ~ "^theorem " p "(RowChecks|LabelChecks) :" { skipping_aggregate=1; next }
  skipping_aggregate { next }
  $0 ~ "^theorem " p "Node[0-9]+ :" { print "set_option maxRecDepth 100000 in"; print "set_option maxHeartbeats 0 in" }
  { gsub(p "RowChecks " p "LabelChecks", "rowOK labelOK"); print; next }
' "$draft" > "$mod/$name.body"

{
  printf 'import CompactCase%sData\n' "$case_id"
  for ((g=0; g<groups; g++)); do printf 'import CompactCase%sChecks%02d\n' "$case_id" "$g"; done
  printf 'namespace Lemora.PureS\n'
  awk -v p="case${case_id}" -v aggregates="$mod/$name.aggregates" '
    $0 == "-- FRONTIER_PROTECTION_OPTIONS" {
      while ((getline line < aggregates) > 0) print line
      close(aggregates)
      print "set_option maxRecDepth 100000 in"
      print "set_option maxHeartbeats 0 in"
      next
    }
    { print }
  ' "$mod/$name.body"
  printf '\nend Lemora.PureS\n'
} > "$mod/$name.lean"
cp "$mod/$name.lean" "$root/problems/wolfram-s-combinator/kernel-batches/compact-modules/$name.lean.txt"
bash "$root/problems/wolfram-s-combinator/kernel-batches/compact-modules/compile.sh" "$name"

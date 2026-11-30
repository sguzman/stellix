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
    $0 ~ "^theorem " p "(RowChecks|LabelChecks) :" { print "set_option maxRecDepth 100000 in"; print "set_option maxHeartbeats 0 in" }
    { print }
  ' "$draft"
  printf '\nend Lemora.PureS\n'
} > "$mod/$name.lean"
cp "$mod/$name.lean" "$root/problems/wolfram-s-combinator/kernel-batches/compact-modules/$name.lean.txt"
bash "$root/problems/wolfram-s-combinator/kernel-batches/compact-modules/compile.sh" "$name"

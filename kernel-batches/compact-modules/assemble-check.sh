#!/usr/bin/env bash
set -euo pipefail
case_id="${1:?case id required}"
group="${2:?group required}"
[[ "$case_id" == 74 || "$case_id" == 75 ]]
[[ "$group" =~ ^[0-9]+$ ]]
root="$(git rev-parse --show-toplevel)"
mod="$root/.workspace/compact-modules"
name="CompactCase${case_id}Checks$(printf '%02d' "$group")"
if [[ "$case_id" == 74 ]]; then
  if (( group < 31 )); then family=Row; start=$((group * 4)); count=15826; blocks=124
  else family=Label; start=$(((group - 31) * 4)); count=20461; blocks=160; fi
else
  if (( group < 25 )); then family=Row; start=$((group * 4)); count=12603; blocks=99
  else family=Label; start=$(((group - 25) * 4)); count=16438; blocks=129; fi
fi
(( group < 71 )) || [[ "$case_id" == 75 ]]
if [[ "$case_id" == 75 ]]; then (( group < 58 )); fi
check="case${case_id}${family}Check"
func="$check"
end=$((start + 4))
(( end <= blocks )) || end="$blocks"
{
  printf 'import CompactCase%sData\nnamespace Lemora.PureS\nnamespace CompactParallel\n' "$case_id"
  for ((i=start; i<end; i++)); do
    printf 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
    printf 'theorem %s%d : checkBlock128 %s %d %d = true := by decide\n' "$check" "$i" "$func" "$count" "$i"
    printf '#print axioms %s%d\n' "$check" "$i"
  done
  printf 'end CompactParallel\nend Lemora.PureS\n'
} > "$mod/$name.lean"

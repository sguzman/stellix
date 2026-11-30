#!/usr/bin/env bash
set -euo pipefail
shard="${1:?shard id required}"
[[ "$shard" =~ ^[0-5]$ ]]
root="$(git rev-parse --show-toplevel)"
src="$root/problems/wolfram-s-combinator/kernel-batches/compact-modules"
for task in $(seq 0 128); do
  (( task % 6 == shard )) || continue
  if (( task < 71 )); then case_id=74; group="$task"
  else case_id=75; group=$((task - 71)); fi
  bash "$src/assemble-check.sh" "$case_id" "$group"
  name="CompactCase${case_id}Checks$(printf '%02d' "$group")"
  cp "$root/.workspace/compact-modules/$name.lean" "$src/$name.lean.txt"
  bash "$src/compile.sh" "$name"
done

#!/usr/bin/env bash
set -euo pipefail
root="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
common_git_dir="$(git -C "$root" rev-parse --git-common-dir)"
repo_root="$(cd "$(dirname "$common_git_dir")" && pwd)"
fc="$repo_root/.workspace/formal-conjectures"
cd "$fc"
module="Frontier14Machine13Root"
source="$module.lean"; output="$module.olean"; log="$module.log"; cache_key="$module.cache-key"
expected_axioms="depends on axioms: [propext, Classical.choice, Quot.sound]"
for row in {0..37}; do
  part="Frontier14Machine13Root${row}"
  data_fingerprint=$(sha256sum Frontier14Machine13Data.olean | cut -d ' ' -f 1)
  expected_key="machine13-root-v2 fixed-s0=0 row=$row states=38 data-sha256=$data_fingerprint lean=leanprover/lean4:v4.33.1"
  [[ -s "$part.lean" && -s "$part.olean" && -s "$part.log" && -s "$part.cache-key" ]]
  [[ $(cat "$part.cache-key") == "$expected_key" ]]
  grep -Fq "$expected_axioms" "$part.log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$part.log"; then echo "forbidden axiom or error in $part.log" >&2; exit 1; fi
done
input_fingerprint=$(sha256sum Frontier14Machine13Root{0..37}.olean | sha256sum | cut -d ' ' -f 1)
key="machine13-root-assembly-v1 rows=0..37 input-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"
if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] && [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then echo "CACHED $module"; cat "$log"; exit 0; fi
{
  for row in {0..37}; do echo "import Frontier14Machine13Root${row}"; done
  cat <<'EOF'
namespace Lemora.PureS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f14BacklogMachine13Root : ∀ x y z, f14BacklogMachine13HeadRel
    (f14BacklogMachine13Op (f14BacklogMachine13Op
      (f14BacklogMachine13Op 0 x) y) z)
    (f14BacklogMachine13Op (f14BacklogMachine13Op x z)
      (f14BacklogMachine13Op y z)) := by
  intro x y z
  fin_cases x
EOF
  for row in {0..37}; do echo "  · exact f14BacklogMachine13Root${row} y z"; done
  cat <<'EOF'
#print axioms f14BacklogMachine13Root
end Lemora.PureS
EOF
} > "$source"
LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
grep -Fq "f14BacklogMachine13Root'" "$log"
grep -Fq "$expected_axioms" "$log"
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler|error\(lean\.|error:' "$log"; then echo "proof or axiom audit failure in $log" >&2; exit 1; fi
printf '%s' "$key" > "$cache_key"

#!/usr/bin/env bash
set -euo pipefail

# Run from the pinned formal-conjectures checkout after
# assemble-machine11-root.sh succeeds. This checks the remaining machine-11
# certificate fields and the exact case-89 protection theorem in isolation.
module="Frontier14Machine11Case89"
source="$module.lean"
output="$module.olean"
log="$module.log"
cache_key="$module.cache-key"
input_fingerprint=$(sha256sum Frontier14Machine11.olean Frontier14Machine11Root.olean | sha256sum | cut -d ' ' -f 1)
key="machine11-case89-v1 inputs-sha256=$input_fingerprint lean=leanprover/lean4:v4.33.1"

if [[ -s "$output" && -s "$source" && -s "$cache_key" ]] &&
   [[ $(cat "$cache_key") == "$key" ]] && [[ "$output" -nt "$source" ]]; then
  echo "CACHED $module"
  [[ -f "$log" ]] && cat "$log"
  exit 0
fi

cat > "$source" <<'EOF'
import Frontier14Machine11Root
namespace Lemora.PureS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14BacklogMachine11Certificate : ObservationCertificate (Fin 49) where
  s0 := 0
  h0 := 1
  op := f14BacklogMachine11Op
  headRel := f14BacklogMachine11HeadRel
  argRel := f14BacklogMachine11ArgRel
  bad := f14BacklogMachine11Bad
  accept := f14BacklogMachine11Accept
  root := f14BacklogMachine11Root
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide
#print axioms f14BacklogMachine11Certificate

def f14BacklogCase89Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app .s .s) .s))) .s)) (.app .s (.app .s (.hole 0)))))
def f14BacklogCase89Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app .s .s) .s))) .s)) (.app .s (.app .s (.hole 0)))))
theorem f14BacklogCase89_entry : SymbolicSteps f14BacklogCase89Input f14BacklogCase89Entry := by
  exact (SymbolicSteps.refl _)
theorem f14BacklogCase89_protected : PermanentlyProtected f14BacklogCase89Input := by
  apply observation_certificate_sound f14BacklogMachine11Certificate
  change f14BacklogMachine11Accept (symbolicEval 0 1 f14BacklogMachine11Op f14BacklogCase89Input)
  decide
#print axioms f14BacklogCase89_entry
#print axioms f14BacklogCase89_protected
end Lemora.PureS
EOF

LEAN_PATH="$PWD" lake env lean -o "$output" "$source" > "$log" 2>&1
cat "$log"
for theorem in f14BacklogMachine11Certificate f14BacklogCase89_entry f14BacklogCase89_protected; do
  grep -Fq "Lemora.PureS.$theorem'" "$log"
done
if grep -Eq 'sorryAx|Lean\.ofReduceBool|trustCompiler' "$log"; then
  echo "forbidden axiom in $log" >&2
  exit 1
fi
printf '%s' "$key" > "$cache_key"

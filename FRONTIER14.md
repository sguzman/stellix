# W2-CL — Fourteen-leaf frontier

## Exact finite sweep

<badge color="success">Exhaustive enumeration completed</badge>

- Pure binary S-trees: **742,900** (Catalan number \(C_{13}\)).
- Divergent erasures under the pinned normalization automaton: **477,885**.
- Single-origin markings examined: **6,690,390**.
- Explicitly exposed: **6,317,434**.
- Certified by the current regular compositional certificate: **372,773**.
- Rescued by head-first reachability at node caps 8, 32, 128 and leaf cap 512: **0**.
- Remaining unknown: **183**.

Unknown origin histogram (zero-based preorder leaf position):

| Origin | Unknowns |
|---:|---:|
| 11 | 2 |
| 12 | 26 |
| 13 | 155 |

All positions 0–10 have zero unknowns. The 183 exact inputs are preserved in `FRONTIER14_UNKNOWN.txt`.

## Method and limits

The campaign used the current unified compositional certificate, `classify_origins_with` with 40 development rounds and a 12,000-node DAG cap, then attempted head-first reachable-state search on each unknown at node caps 8, 32 and 128 (leaf cap 512). The exhaustive tree count and origin accounting identity passed. The run was CI job 141162969708 in workflow run 46204186856, on branch `research/frontier14` commit `6aba122db277f4ee236314de8b48e1f2146ee6d8`; runtime 22.56 seconds. This is a complete finite classification only at fourteen leaves. `Unknown` means the chosen finite budgets and recognizer did not decide that marking; it is not evidence of permanent protection or of exposure.

## Next mathematical target

The residuals concentrate at the last three preorder leaves (2, 26, 155). Analyze their common structural suffix and test stronger observation languages before increasing the global search budget. In particular compare the T14-extended certificate and the seven D-family grammars, then derive a shared grammar for the new terminal-leaf residuals if the structure supports it. Do not claim all fourteen-leaf markings classified until every one is either given an explicit exposure witness or a kernel-checked protection certificate. No general regularity, decidability, universality, novelty, or prize claim.

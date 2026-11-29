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

The campaign used the current unified compositional certificate, `classify_origins_with` with 40 development rounds and a 12,000-node DAG cap, then attempted head-first reachable-state search on each unknown at node caps 8, 32 and 128 (leaf cap 512). The exhaustive tree count and origin accounting identity passed. The run was CI job 141162969708 in workflow run 46204186856, on branch `research/frontier14` commit `6aba122db277f4ee236314de8b48e1f2146ee6d8`; runtime 22.56 seconds. This is exhaustive finite enumeration at fourteen leaves, with incomplete classification. `Unknown` means the chosen finite budgets and recognizer did not decide that marking; it is not evidence of permanent protection or of exposure.

## Next mathematical target

The residuals concentrate at the last three preorder leaves (2, 26, 155). Analyze their common structural suffix and test stronger observation languages before increasing the global search budget. In particular compare the T14-extended certificate and the seven D-family grammars, then derive a shared grammar for the new terminal-leaf residuals if the structure supports it. Do not claim all fourteen-leaf markings classified until every one is either given an explicit exposure witness or a kernel-checked protection certificate. No general regularity, decidability, universality, novelty, or prize claim.

## Residual structure

Parsing all 183 stored trees gives the following exact shape summaries:

- Root split (left leaves + right leaves): `1+13: 14`, `4+10: 63`, `5+9: 55`, `6+8: 17`, `12+2: 9`, `13+1: 25`.
- Root left-spine arity: `1: 14`, `3: 97`, `4: 67`, `5: 5`.
- Marked-leaf depth: `2: 10`, `3: 114`, `4: 35`, `5: 19`, `6: 5`.
- Root-to-mark path counts: `RR: 9`, `RRR: 114`, `RRRR: 26`, `RRRRR: 5`, `RRRRRR: 1`, `LR: 1`, `LRRR: 9`, `LRRRR: 13`, `LRRRRR: 2`, `LLRRRR: 1`, `RLRRR: 1`, `RLRRRR: 1`.

Thus every residual mark is in preorder position 11, 12, or 13, and the overwhelming majority lie on the final right spine. This is a useful structural clue, not yet a grammar or proof.


## T14-extended certificate follow-up

The separate extended-certificate campaign completed successfully in CI run
46204439397, job 141163744238, at commit
`ac25db05389e21692330f146300ed8d365e17dd0` (234.79 seconds).

Using the T14-extended compositional certificate and head-first budgets
128, 512, 2,048 and 8,192 nodes (leaf cap 1,024) gives:

- Exposed: 6,317,434 (unchanged).
- Certified: 372,775, an increase of only two.
- Pre-search unknown: 181.
- Rescued by head-first reachability: zero.
- Remaining unknown: 181, at positions 11: 2, 12: 26, 13: 153.

The stronger certificate therefore adds only two proofs, and increasing the
head-first budget does not resolve the other 181. These remain unknown, not
evidence of either permanent protection or exposure.

The next isolated CI campaign at commit
`7d5f885e6ce0dc6c12f0c14f2c6e8319f0975f43` tests an 80-round/48,000-node
shared-development retry and all seven audited D-family languages plus the
T14 grammar. Its result is recorded below.

## Audited D-family follow-up — completed

CI run [46204737613](https://github.com/sguzman/lemora/actions/runs/46204737613), job 141164688502, tested commit `7d5f885e6ce0dc6c12f0c14f2c6e8319f0975f43`. Exactly one opt-in test passed in 426.24 seconds; routine Lean and verifier jobs were intentionally skipped. Results: 183 initial unknowns, 2 T14-extended hits, 2 deeper-development certificate hits, then 82 additional first-hit matches to audited observation certificates. No new exposure witnesses. First-hit counts: T14=0, D1=14, D2=7, D3=7, D4=14, D5=7, D8=16, D10=17. Final unresolved count: 97. Accounting: 6,317,434 exposed + 372,859 computationally certified + 97 unknown = 6,690,390 markings. The new fourteen-leaf instances have not been individually checked by Lean. The log printed only the first 32 of 97; the original 183 exact inputs remain available.

## W2-CM — compositional certificate lifts and full residual export

Commit `4ba67e959ec5e8ce6e87739efe0c4001b3fbd323` extends the isolated campaign with complete baseline/final residual logging, root-to-mark path and sibling-leaf-count profiles, and separate compositional closures of the eight existing T14/D-family observation languages (construction cap 300, quotient and exact observation audit before use). Test direct membership first, then sound head-first reachability (256 nodes, 1024 leaves) for the 97 residuals. Separate lifts intentionally avoid a potentially explosive joint product. Structural signatures are diagnostics, not proofs of equivalent behavior. Require the prior count of 97 and accounting of every newly classified marking. No new classification claim until actual CI results are inspected. A failed construction or capped reachability is not a negative result. If a lifted language fails the audit, the test fails and its result must not be used. Next: collect all exact residuals from the completed log and use the profiles to construct a common suffix grammar or a justified combination of certificate languages.

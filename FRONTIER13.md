# Thirteen-leaf frontier — W2-BM

Exact CI run [46174805978](https://github.com/sguzman/lemora/actions/runs/46174805978), job 141070993604, head e9cc6dd053850d832ebb9dbd305301712e834812. 208012 pure trees, 119946 divergent according to the attributed normalization table. Of 1559298 divergent initial origins, 1483251 exposed, 76033 certified by finite entry into compact C, 0 additionally rescued by head-state search, 14 unknown. Shared development cap 40 rounds/12000 DAG nodes; fallback 8/32/128 concrete nodes and 512 leaves. Unknown is not evidence of permanent protection or nonmembership in Pre*(C). Test runtime 4.76s, no baseline speedup claim.

Exact marked templates; H denotes one initial inert occurrence, application fully parenthesized, origin indices zero-based.

| ID | Template | Origin | Rounds | DAG nodes |
|---|---|---:|---:|---:|
| T1 | `(((S(SS))S)((S(((SS)S)((SS)S)))(SH)))` | 12 | 40 | 10392 |
| T2 | `(((S(SS))S)((S((S((SS)S))(SS)))(SH)))` | 12 | 38 | 12000 |
| T3 | `(((S(SS))S)((S((S(S((SS)S)))S))(SH)))` | 12 | 40 | 9366 |
| T4 | `(((S(SS))S)((S((S((SS)(SS)))S))(SH)))` | 12 | 40 | 5328 |
| T5 | `(((S(SS))S)((S((S((S(SS))S))S))(SH)))` | 12 | 40 | 8560 |
| T6 | `(((S(SS))S)((S((S(((SS)S)S))S))(SH)))` | 12 | 40 | 5327 |
| T7 | `(((S(SS))S)((S(((S(SS))(SS))S))(SH)))` | 12 | 40 | 10398 |
| T8 | `(((S(SS))S)((S((((SS)S)(SS))S))(SH)))` | 12 | 40 | 3437 |
| T9 | `(((S(SS))S)((S((((S(SS))S)S)S))(SH)))` | 12 | 40 | 3246 |
| T10 | `(((S(SS))(SS))((S((S((SS)S))S))(SH)))` | 12 | 36 | 12000 |
| T11 | `((((SS)S)(SS))((S((S((SS)S))S))(SH)))` | 12 | 40 | 3713 |
| T12 | `((((S(SS))S)S)((S((S((SS)S))S))(SH)))` | 12 | 40 | 3379 |
| T13 | `((((SS)S)(S((S((S((SS)S))S))(SH))))S)` | 11 | 35 | 12000 |
| T14 | `((((S(S(S(SS))))(S(S(SS))))(S(SS)))H)` | 12 | 21 | 12000 |

T1–T12 share the exact shape L (S P (S H)) with pure L,P. T1–T9 have fixed L=S(SS)S and six-leaf P; T10–T12 have fixed P=S((SS)S)S and five-leaf L. T13 contains the same five-leaf P and a different enclosing context; T14 has an outer trailing H and the independent-tower family shape. These are syntactic groupings, not safety proofs. Analyze shared recurrence hypotheses first. No general completeness, novelty, or prize claim.

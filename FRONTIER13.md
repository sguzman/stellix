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

## W2-BN — Exact recurrence-family reduction

Normalize only the pure L and P subexpressions in T1–T12, leaving D=S P(S H) and the surrounding application intact. The following four pairs have common marked contextual descendants by pure normalization: T1/T7, T4/T6, T8/T9, T11/T12. Explicit common normalized P values for the first three are S A(S A), S((SS)(SS))S, S L0(S L0), where A=(SS)S and L0=S(SS)S; for the last pair the common L is S(SS)(S(SS)) and P=S A S. Confluence and persistent unsafety imply permanent protection is invariant under finite reduction, so fourteen residuals reduce to ten logically independent representative obligations (eight F3-like, T13, T14). They are not yet solved.

For T1–T9, two head contractions of L0 D give S(S D)(D(S D)), hence safety reduces to the active argument D(S D), since the outer S with two arguments never activates and S D is protected. For T10, two head contractions yield S((SS)D)(D((SS)D)); for T11, three yield S((S(SS))D)(D((S(SS))D)); T12 has the same latter endpoint after one extra step. Unlike the original F3, the new initial seeds (SS)D and (S(SS))D are not in the old V grammar. Generalization requires genuine new closure, not just relabeling the original proof.

Opaque-variable head traces of the P Z macros (Z treated as an inert atom, not reduced) partition the nine P variants into six exit forms. With B=SS, A=BS, L0=S B S, and juxtaposition left associated:

| Cases | Head terminal form of P Z |
|---|---|
| T1,T7 | Z r ((S Z)r), r=(S A)Z |
| T2 | Z r ((S Z)r), r=B Z |
| T3 | Z r ((Z(S Z))r), r=(S(S Z))(Z(S Z)) |
| T4,T6 | Z(S Z)((B Z)(S Z)) |
| T5 | Z r ((S Z)r), r=(Z(S Z))(S Z) |
| T8,T9 | Z r (((S L0)Z)r), r=(Z(S Z))((S L0)Z) |

All are finite head identities for arbitrary substituted Z by compatibility, even if Z itself has redexes: stop at the first use of Z as head. However several r contain Z in function position, unlike the original V grammar, so membership in a new protected recurrence class is not automatic. T13 enters D applied to S(S D)S with an extra suffix; T14 has a pure active prefix with trailing H and after four head contractions activates H as argument to a pure three-argument S prefix (not as function). Further analysis must prove observation closure or find exposure. No claim that finite safe traces imply permanent protection.

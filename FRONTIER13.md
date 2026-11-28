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


## W2-BO — T14 permanent protection by a mutually recursive pure grammar

Put B=SS, V=S B, X=S V V. T14 is S(S V)(S V)V H, whose first head contraction is X X H. Define two least pure tree languages R and A by the mutually recursive productions (application left associated):
- R ::= X | V R | A.
- A ::= R R | S S R A | S A A.

All occurrences in a production are independent. R has S head of arity at least two, as does A. A has either arity at least three or the form S a b with a,b in A (arity two). Prove the latter assertion and closure under head contraction simultaneously by structural induction on grammar derivations. X and V r have arity two. In A=R R the left R has arity at least two, hence the application has arity at least three. If the left R is X, the root contraction X r -> (V r)(V r) belongs to A. If the left R is V u, then (V u)r -> (B r)(u r)=S S r (u r), with u r in A. If the left R is an A member of arity two, it is S a b and the contraction yields (a r)(b r) in A. If the left R is an A member of arity >=3, its head contraction remains A by induction, hence the full application's head contraction remains A=R R. The production S S r a contracts to S a (r a), with a and r a in A. The production S a b has arity two and no head contraction. This proves the structural assertions with no bound on terms or steps.

Now let E ::= A H | E E, and let O contain every pure term, H, and every E term. Every E term has S head of arity >=3 by induction on its grammar derivation. For A H, if A has a head contraction it stays A, so the whole step remains E; otherwise A=S a b, a,b in A, and (S a b)H -> (a H)(b H) in E. For E E the head step takes place in the left E and remains E by induction. Every spine argument of A H is pure or H, and every spine argument of E E is inherited from its left child or is its right E child. Thus O is observation closed, contains no applied-hole head, and certifies permanent protection by the established observation theorem. Since X X is in A, X X H is in E, and the T14 predecessor is permanently protected by confluence and persistent unsafety.

This is an unbounded analytical proof resolving T14, not merely a bounded safe trace. It does not establish whether T14 has a descendant in the older compact certificate C. Nine representative obligations remain, covering thirteen residual origins. The proof is not yet formalized in Lean or independently checked by a grammar automaton. Next materialize R/A/E as a regular recognizer and audit exact observation closure; then examine T1–T13. No novelty or prize claim.

## W2-BP — Exact finite T14 grammar certificate

Independent reachable bottom-up bitmask saturation of the W2-BO R/A/E grammar (flags pure, H, S, B, V, S V, X, R, A, B R, S A, E) gives 13 raw states, 12 accepting; exact head relation has 6 pairs and spine-argument relation 50 pairs, zero forward observation crossings, zero accepting bad heads. Contextual language minimization gives 11 states, 10 accepting, 6 head pairs and 41 argument pairs with the same zero violations. This independently validates the observation-closure argument for all recognized templates, not a finite sample of T14 traces. Raw masks in reachable order: [5,2,9,0,1,17,33,193,513,129,385,1025,2048]. Rust grammar constructor and exact regression staged at b885c320a358bcc559999f36c884fa69ee5d2b6e on research/wolfram-t14-grammar; source persistence verified, Rust CI pending. The T14 head reduct is accepted by this grammar; its rejection by older C is included as a regression but does not establish exclusion from Pre*(C). Thirteen residuals still unknown. Next unify with the compact certificate, and return to the D family rather than treating T14 as the original prize solution.

## W2-BQ — Unified extension and remaining scope

Independent exact synchronous product saturation of U=G union F3 union O with the minimized T14 grammar produces 93 reachable states, also 93 minimal. Applying contextual-preorder antichain compositional closure yields 107 reachable summaries, minimizing to 65 states (64 accepting). Sound by union of observation-safe languages and protected substitution. All fourteen original residual templates still reject this direct 65-state recognizer, including T14 itself; its one-step head reduct is in the new seed by W2-BO. This is a stronger direct certificate but not a solution for the remaining thirteen origins. Do not infer nonmembership in the new unbounded predecessor closure. Rust constructor and regression at 1ae6ed3df94d989be23c708689a6c7887926329d, pending CI. Next prioritize D-family recurrence rather than repeating comp/unification; in particular T10/11/12 seed arguments have arity two and need a stronger invariant than V. Official submission eligibility still unresolved.

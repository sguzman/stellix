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


## W2-BR — Generalized D recurrence with an active-prefix invariant (T10–T13)

Fix B=SS, A0=BS, P=S A0 S and D=S P(S H), as in the original F3. The exact macro is
  D z -> (P z)K(z) -> (A0 z)(S z)K(z) -> ((S z)(S z))(S z)K(z) -> z(S z)((S z)(S z))K(z),
where K(z)=S H z. The prefix before K(z) has a redex throughout the intermediate stages. No head step contracts inside z until the final displayed term. Treat D as a distinguished atomic symbol, and K(z) as a tagged frozen suffix which expands to S H z. Ordinary S contraction on this compressed syntax and the displayed D macro (a single compressed head step) are interpreted by the corresponding finite sequence of actual head steps. Tags are proof annotations, not new reductions of pure S.

Define mutually inductive classes G (good) and J (permanently active prefix):
  G ::= D | S G | S S G | S B G | S(S G)S | G G | J K(G)
  J ::= D G | (G G) G | J G | J K(G).
Application is left associated, and repeated G occurrences are independent. Every J is G by induction. In compressed syntax the head of G is D or S with at least one argument; every J has an available compressed head step. A G with no compressed head step has one of these forms: D, S g, S g h, S S g, S B g, S(S g)S (g,h in G). Indeed G G has a head step unless its left member is an S-headed one-argument term; that gives S g h. J K(G) always has a head step in J. These statements are structural, with the obvious D arity zero convention.

Prove simultaneously that a compressed head step on G stays G, and on J stays J. The only nontrivial cases are applications. For G G, if the left G has a step, use the smaller derivation. Otherwise the case D x invokes the D macro, whose result is J K(x) since x, S x, (S x)(S x) all belong to G. S g applied to x has no step. The four arity-two cases S g h, S S g, S B g, S(S g)S applied to x contract respectively to (g x)(h x), (S x)(g x), (B x)(g x), ((S g)x)(S x). All are G; B x=S S x is an explicit G production. For J=(g x)y, if g has a compressed head step, the result is (g' x)y in J by G closure. If g=D, the macro result for D x is J and appending y preserves J. If g=S h, contraction gives (h y)(x y) in J since h,y,(x y) are G. For the four arity-two cases, apply the preceding contractions to g x while keeping y. The resulting term belongs to J: (g1 x)(g2 x)y, (S x)(h x)y, (B x)(h x)y, ((S h)x)(S x)y, respectively. Each has the form (G G)G (in the first and last case the leftmost operand may itself be an application). For J=D G use the macro; J G and J K(G) lift the induction hypothesis, since J already has a compressed head step. Thus J cannot stall, and its K suffixes are never consumed by its head reductions. This proof uses structural induction on the grammar derivations, not a bounded run.

To pass from compressed macros to actual observation closure, include all expansions of G,J,K(G), every pure term, H, S H, and the three intermediate D macro phase prefixes (P z), (A0 z)(S z), ((S z)(S z))(S z), each followed by K(z) and any G or K(G) suffix list. Also include the intermediate phases when embedded as the active left prefix of a larger G or J; equivalently close the phase-prefix class under appending G and K(G). All have actual S head of arity at least three and contract to the next phase or the final G/J expression. No applied-H head is present. For any expanded G/J, every actual spine argument is either an expanded G, a K(G), a pure term, or S H (the fixed arguments of D); special G productions contribute only G or pure S/B. For K(G)=S H g, the arguments are H and g and no head step exists; for D alone, P and S H are safe. The macro phases have arguments among G, K(G), pure terms, and S H. If a D macro is lifted along a spine, any existing trailing arguments are G or K(G) by the grammar. Thus this expanded class is closed under actual head contraction and spine-argument descent. The established observation theorem gives permanent protection of all expansions in G and J.

T10 has z=B D=S S D in G, T11/T12 have z=(S B)D=S B D in G, and T13 has z=S(S D)S in G. The verified finite head prefixes of W2-BN send T10–T12 to S z(D z), with z and D z protected; this two-argument S wrapper is frozen. T13 reaches (D z)(S z) in three head contractions, in J. Backward preservation by confluence/persistent unsafety proves permanent protection of all four. Together with T14, five of the fourteen residuals now have analytical unbounded proofs, leaving T1–T9 (six normalized representative obligations). These four new results are not yet Lean formalized or independently finite-automaton audited. The tag grammar is a proof device; naive concrete pattern matching may admit overlaps and must be independently checked. No inference about Pre*(C), external novelty, or original prize solution.


## W2-BS — All fourteen residuals resolved by exact finite certificates

Independent finite saturation of the original W2-BR grammar gives 27 raw states, 23 accepting, 33 head pairs and 223 argument pairs, zero violations. Generalize G by adding S A0 G, S L0 G, A0 G, L0 G (A0=(SS)S, L0=S(SS)S), retaining all other productions. For each normalized P variant, use its exact fixed D=S P(S H), K=S H G. Generate Phase productions by starting with P Z, taking head steps until the first opaque Z head, replacing each occurrence of Z independently by G and appending K to each pre-exit phase. Close Phase under suffix G and K. O includes Pure, H, S H, G, J, K, Phase. Binarize patterns into auxiliary nonterminals and saturate bottom-up membership bitsets, including unit productions. The following exact reachable-state and observation-relation counts were independently computed in JS:

| Inputs | Raw states | Accepting | Head pairs | Argument pairs | Head/argument crossings, accepting bad heads |
|---|---:|---:|---:|---:|---|
| T1,T7 | 30 | 28 | 35 | 296 | 0,0,0 |
| T2 | 30 | 28 | 34 | 297 | 0,0,0 |
| T3 | 38 | 36 | 50 | 488 | 0,0,0 |
| T4,T6 | 32 | 28 | 36 | 276 | 0,0,0 |
| T5 | 39 | 37 | 68 | 654 | 0,0,0 |
| T8,T9 | 40 | 38 | 69 | 691 | 0,0,0 |
| T10–13 | 29 | 27 | 34 | 266 | 0,0,0 |

Exact contextual BFS from the original thirteen marked inputs finds accepted descendants at respective depths [1,0,0,0,0,1,2,3,4,1,2,3,3]. By the observation characterization and backward preservation of permanent protection, each original input is permanently protected. T14 is covered by W2-BO/BP. This resolves all fourteen original residuals, conditional only on the established observation/confluence arguments and correctness of finite computations, not on eventual stabilization of finite traces. Updated divergent-origin totals for thirteen leaves: 1,483,251 exposed, 76,047 permanently protected, zero unresolved, total 1,559,298; exhaustive normalization classification still uses the attributed normalization table.

Rust binary/unit grammar productions and independent exact observation audit plus finite-entry regression for all thirteen inputs committed 27869cbbc2678500db7137376b5681333da74f25 on research/wolfram-t14-grammar. Rust execution and new Lean formalizations pending. PR #9 solver merged 8857205e17037873ebc69ec4660602c667454ef9 after 121 clean axiom outputs and Rust success. The grammar branch predates solver merge: integrate without losing either implementation. No general completeness, novelty, official submission or prize solution claim.

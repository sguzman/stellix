# W2-G — Decidable finite protected skeleton certification

2026-11-28 UTC. Extends PROTECTED_SKELETONS.md with a general symbolic explorer and an exact mathematical decision criterion. No claim of arbitrary event decidability or novelty.

## Erasure to pure S

Let E replace each inert hole label by S, preserving applications. Every symbolic S step erases to an actual pure S step (the same address, with the rule variables instantiated by erased subtrees). For a protected template, the converse holds at each address: a redex of E(P) has its three application nodes already present in P, and its head S cannot be an erased hole. If the head were a hole it would be a left child, contrary to protection. Thus the concrete redex-address set of E(P) is exactly the symbolic one, and contraction commutes with erasure. This statement only reflects steps at protected templates, not arbitrary templates.

Waldmann, The Combinator S, Information and Computation 159 (2000), DOI 10.1006/inco.2000.2874, Section 2 explicitly states that weak and strong normalization coincide, because the system is orthogonal and non-erasing; Section 4 and Theorems 55–56 give decidability/regularity of normalization. Section 3 Proposition 4 credits the earlier no-cycle result to Bergstra and Klop. Inspected extracted text at https://core.ac.uk/download/pdf/82822105.pdf; screenshot retrieval returned HTTP 403. These are prior results, not our novelty.

## Exact decision criterion

A finite protected closure means the entire symbolic descendant set is finite AND every member is protected. Such a closure is decidable as follows:

1. Decide strong normalization of E(P) using Waldmann's pure-S normalization decision procedure.
2. If E(P) is not strongly normalizing, answer no to the combined finite-protected-closure property. Indeed, if every symbolic descendant were protected, every finite prefix of an infinite erased path could be lifted inductively at the same redex addresses, giving an infinite symbolic path. A finite symbolic descendant set cannot support that path: its erasure would give a pure-S cycle, contrary to the no-cycle result. This does NOT tell us whether an unsafe descendant exists.
3. If E(P) strongly normalizes, every symbolic path must terminate because erasure preserves steps. By finite branching and Konig's lemma the full symbolic reduction tree is finite. Exhaust symbolic BFS, rejecting if any unprotected template occurs; otherwise the completed closure certifies the property.

Hence the bounded explorer's Budget outcome is an implementation resource limitation, not a mathematical undecidability of finite protected closure. The total theorem uses a known pure-S normalizer decision procedure that has not yet been integrated or independently kernel-replayed in Lemora. It does not decide protection alone for nonnormalizing erased terms. It also does not decide unbounded symbolic regular events.

## Elementary no-cycle refinement

For a pure-S tree t, let L(t) count leaves and D(t) sum their depths from the root. L never decreases. At a root contraction with unchanged L the duplicated argument must have one leaf, hence be S. Then D of the source minus D of the target is exactly L(x)>0: the x subtree rises one level, y is unchanged, and the removed S at depth three cancels the added depth contribution of the duplicated leaf. The same strict decrease holds in a context when L is unchanged, because the context's extra depth contribution is the same. Thus every step either increases L or preserves L and strictly decreases D; no finite cycle is possible. For any fixed finite alphabet of inert holes, erasure therefore also rules out symbolic cycles. This is an elementary independent proof of a known no-cycle fact, not a global termination argument. Two new Lean drafts cover step erasure and the fixed-size depth decrease.

## Implementation and exact boundaries

New Rust module symbolic.rs implements labeled templates, protected-shape recognition, erasure, contextual addresses, size-preflight contraction and exhaustive closure. It returns Complete only after all successors are explored, Unsafe with a concrete discovered offending symbolic template, or Budget if the state/leaf cap prevents certification. Future-state evaluation recomputes the closure and unions exact setwise algebra evaluations; it requires exact nonempty supplied future-state sets for every used hole and does not claim to infer them for arbitrary terms. The future-state theorem remains conditional on protection. The total normalization-based precheck above is not implemented. Five tests cover the two-phase closure, actual function-position exposure, infinite protected wrapper budget, consistency with the specialized evaluator, and erasure/reflection on a finite example. Previous W2-F Rust and manuscript jobs passed; new CI pending.

## Next

A genuinely infinite protected skeleton can already occur by placing the Zachos seed under a frozen head alongside a hole, so protection cannot imply finite closure. The next useful route is to extract a finite regular normalizer from Waldmann's published grammar and use it to implement the exact finite-closure classifier; then examine infinite skeletons with holes in the evolving active region rather than only frozen side components. General function-position interactions and unbounded regular-event reachability remain unresolved. No prize, contribution or novelty claim.

## W2-H — Checked algebraic divergence filters (2026-11-28 UTC)

The published 38-state partial normalization automaton is reproduced in Figure 11, printed p. 16, of https://www.cs.ru.nl/~henk/BEKW.pdf (Theorem 9, p. 15). Add a rejecting sink to totalize. Screenshot inspected; a preliminary manually transcribed table failed 141 of 39^3 S identities and was discarded, not assumed to be the published automaton. Direct PDF download from the execution container failed DNS. Exact source integration remains pending. The normalization theorem itself is prior art (Waldmann 2000).

For any finite bottom-up algebra with leaf state s and operation d, compute the least state set F containing s and closed under d(s,x) and d(d(s,x),y) for x,y in F. This is exactly the set of states of pure-S normal forms, by induction on the normal-form grammar N = S | S N | S N N and on the fixed-point construction. Independently compute the exact existential contextual one-step relation R using the W2-A algorithm, and let B be the backwards graph closure of F along R. Then D = realized states minus B is the largest union of realized algebra states that excludes all normal forms and is closed under concrete S reduction. For maximality, any forward-closed union of realized states that meets B would include an entire abstract path to F, by the existential definition of each edge; it would therefore contain a normal form. This does not assert that arbitrary abstract paths lift to concrete paths. Every term in D is nonnormalizing, regardless of accuracy of a candidate table as a normalization recognizer. By W2-G erasure reflection, a protected template whose erasure lies in D cannot have finite protected closure. A negative certificate does not settle protection alone. Lack of a certificate is inconclusive.

Implemented in search/src/symbolic.rs (commit c396262d890c5b7e70ac504f6b7e47272b7457eb), with four tests covering grammar, false-positive redex detector, unsafe witness and exhaustive 32 two-state algebras. Tests not yet run. This is a sound generic filter, not a total recognizer until a verified complete normalization algebra is supplied. No novelty or general universality claim.

# W2-A — Exact one-step state abstraction and regular inductive separators

2026-11-28 UTC. An independent elementary specialization of finite-algebra reachability analysis, not a new general tree-automata-completion method or proof of S universality.

## Prior-art check

Waldmann, The Combinator S, Information and Computation 159 (2000), DOI 10.1006/inco.2000.2874, full extracted text https://core.ac.uk/download/pdf/82822105.pdf inspected, especially Theorems 55–56 and conclusion. He proves decidability of normalization and regularity of the normalizing language, using an explicit grammar and checking backward closure by deterministic state triples with the duplicated variable assigned the same state. This is direct prior art for the diagonal rule; not our novelty. PDF screenshot requests failed with HTTP 403; text extraction was available. T. Genet, Completeness of Tree Automata Completion, FSCD 2018, DOI 10.4230/LIPIcs.FSCD.2018.16, abstract inspected: general regular overapproximation/completion is established research. No novelty asserted for the following fixed-algebra formulation. Need distinguish normalization from arbitrary regular event reachability.

## 1. Exact existential one-step image

Fix a deterministic finite algebra (Q,s0,d) on closed S trees. Let P be the least subset containing s0 and closed under d; it is exactly the realizable states by induction in both directions. Form root pairs
 (d(d(d(s0,x),y),z), d(d(x,z),d(y,z)))
for x,y,z in P. The same z is used twice, because the root rule duplicates one identical tree.

Close the pairs under (a,b) -> (d(a,r),d(b,r)) and (d(r,a),d(r,b)) for every r in P. Do not take transitive closure for this one-step computation. Since there are at most |Q|² pairs, finite saturation terminates. The resulting relation R1 is EXACTLY {(eval(t),eval(u)): t -> u}: one direction is induction on the contextual reduction; the other realizes each root state by an arbitrary witness tree (using the same z tree both times) and each contextual state by an arbitrary sibling witness. This exactness is existential over all trees of the specified state, not over a particular input's descendants.

Consequently the regular language L defined by accepting set F is forward closed under S iff no R1 pair goes from F to its complement. This is a decidable exact test of regular inductiveness. The reverse condition checks backward closure. It subsumes the form of the deterministic backward-closure check used by Waldmann, but does not derive his normalization grammar.

## 2. Sound exclusion and an exact characterization of the certificate class

Let t0 be the input and H a regular event detector. Take reflexive transitive closure of R1 starting at eval(t0), or BFS in this finite graph. If no accepted state is reachable, the detector is unreachable in concrete S. Every concrete trace projects to an abstract path. The reverse implication can fail, since two consecutive abstract edges may require different concrete representatives of the intermediate state.

More generally a regular inductive separator I is any regular language containing t0, disjoint from H, and forward closed under S. Its existence is equivalent to existence of a finite-algebra exclusion certificate of the preceding form, allowing refinement of the detector:
* A successful exclusion certificate yields I by taking the inverse image of the reachable abstract state set. It contains t0, excludes the detector, and is forward closed by R1 exactness (soundness alone suffices).
* Given I, take a deterministic product automaton for I and H, and saturate its exact one-step relation. Every reachable abstract state accepts I, by forward closure. All realizable states accepting I reject H by disjointness. Thus the product abstraction excludes H. One can enumerate all finite deterministic automata as candidate separators and decide each containment/closure/disjointness test by finite state products.

This establishes a semidecision procedure for non-reachability WHEN a regular inductive separator exists. Run it in parallel with concrete reachability enumeration to get a total decision algorithm on all instances admitting either a reachable event or a regular inductive separator. The genuine unsolved obligation is whether EVERY non-reachable regular event for S admits such a separator. Neither finiteness of Q nor Waldmann's normalizing-language theorem proves that. This is a precise research target, not a general decidability claim.

## 3. Exact finite diagnostic

For three states 0,1,2 with leaf state 0 and table rows (1,0,1), (2,1,1), (1,0,0), all states are realizable. Exact one-step pairs are all nine ordered pairs EXCEPT (0,2). Replacing the second z in the output by an independent state w spuriously adds (0,2), even after contextual closure. Independent finite enumeration of all transition tables with two or three states found this witness; it is a concrete example of the diagonal requirement, not a proof about all traces. New regression enumerates trees up to nine leaves to check witnesses and verifies the closure computation.

A separate two-state parity algebra gives an example of loss of concrete information: S itself is irreducible and odd-sized, but some odd-sized terms can reduce to even-sized terms, so the state graph cannot exclude the even event from S. Thus the certificate algorithm must return unknown (not reachable) when the abstraction reaches an accepted state. Refining the state algebra may resolve this example.

## 4. Implementation and next

Rust now implements realizable-state closure, exact one-step pairs, forward closure, and sound event exclusion with false explicitly meaning no certificate. Four new finite tests. Lean drafts state_step_sound, state_step_complete, regular_invariant formalize the existential one-step correspondence and safety along concrete traces. The finite closure algorithm itself is not kernel-linked to Rust. Initial Rust CI passed 12/12, first Lean job pending at inspection. New CI pending.

Next seek either an effective regular inductive separator construction for a nontrivial detector family or a concrete S regular-event instance with no regular separator. Investigate monotone finite algebras and invariants under context, and compare known S normalization grammar. Avoid assuming generic tree automata completion terminates on this nonlinear, nonshallow rule. No prize or novelty claim.

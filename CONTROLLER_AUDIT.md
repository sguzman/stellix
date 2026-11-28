# W0 — Controller separation and exact simulation notions

2026-11-28 UTC. Source audit at Forage409/pure-s-combinator-universality-lean4 commit fd31dfb0f018e41fef08f6d5ddef6344a10d29b1; no independent kernel replay or committee adjudication. Distinguish what the source actually proves as stated from the independent elementary deductions below. No external code copied.

## 1. Sponsor and source boundaries

Sponsor primary announcement, https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/ , Basic Setup and Operation sections checked again. The challenge explicitly allows events in infinite evolutions, encoder/detector/decoder, and discusses evaluation-order alternatives. It requires auxiliary computation not to supply universality independently. The sponsor suggests bounded computations as possible evidence, not a formal necessary-and-sufficient criterion for all controllers. The committee decides scope; do not claim a selected-order result is automatically invalid.

Source files inspected at the pinned commit:
- formal_program_free/program_free_cts.lean: pfSelectAddress reads phase and queue data via pfReadState, then pfDecideAction chooses opening a slot or writing a version; pfSelect first checks pfRootHalt, otherwise contracts the selected address or returns stuck. PFTrace is inductively defined by successive .step outputs of pfSelect. pfSelect_step_sound establishes one valid contextual S step, not that every S step is selected. program_free_cts_halting_iff proves halting equivalence on PFTrace, with its converse using determinism and the impossibility of a halt preceding a longer selected trace. This is a nontrivial fixed bare-term controller; the absence of program arguments does not mean the term's encoded program is not interpreted by that controller.
- pfRootHalt tests a designated hub shape, not absence of redexes. pfHaltAutomaton has 11 states and is stated equivalent to the root halt predicate. decodeProgramFreeCTS reads hub and payload frames, active phase status, and queue word, rejecting intermediate opening states. Readback is for selected halted traces, not arbitrary reachable trees.
- formal_controller/halt_tree_automaton.lean: separate TM detector is a bottom-up 11-state automaton whose accepted state feature is isRootHalt; proof by structural induction and finite transition coherence.
- formal_algebra/trivial_rule_separation.lean: TrivialRootResetStep is WalkerEval with control reset to init at the root and a splitTree outcome. It implies a contextual leaf split; the claimed fixed universal theorem is bidirectional halting equivalence along its TrivialRootResetTrace, with a 3-state detector described in monograph section 5.1.
- WOLFRAM_S_PRIZE_SUBMISSION.md sections 5.1–5.2: explicit trivial-rule separation and two short unrestricted S reductions (seven/five steps) that open a protected halt flag or choose an unintended queue branch independent of payload. These concern specific encodings, not all possible encodings.

Source claim remains conditional on independent verification. The repository's controller-separation theorem is itself evidence that membership in a broad finite-state, root-restarted selector class is insufficient to isolate the power of S. It is NOT a proof that every selector in that class is independently universal, or that the particular pfSelect is independently universal on every alternative rule.

## 2. Simulation specification matrix

Let T be finite closed pure-S trees, R the full contextual rewrite relation, E an effective encoder from source instances, H a fixed detector, and D a decoder. For a source instance i, let Stops(i) denote its halting predicate. Define a selector f:T -> Option T with f(t)=some u implying t R u. A selected trace uses iterates of f until it stops.

| Notion | Exact halting property | Status / boundary |
|---|---|---|
| Normal form | Stops(i) iff exists reachable irreducible term | Impossible for effective encoders by Waldmann's decidable normalizability (classical result); does not address events. |
| Controlled selected trace | Stops(i) iff exists k with H(f^k(E(i))) | Competing work states such equivalence for its own fixed controllers. Independent replay and sponsor criterion audit outstanding. |
| Predetermined ordinary strategy | Same equivalence, but f is fixed by a program-independent ordering of redex addresses (e.g. leftmost outermost), not a data-aware simulated instruction | No general proof/disproof located in this audit. |
| Unrestricted existential event | Stops(i) iff exists t with E(i) R* t and H(t) | Forward implication follows from sound selected steps; converse does not. Competing work identifies shortcuts for particular encodings. |
| Strategy-robust event | Halting source implies appropriate event/readback on every specified fair or admissible trace; nonhalting source implies no such event | Stronger than selected equivalence; fairness and trace termination must be defined. Not established. |

For the last three notions, require exact output fidelity and explicit resource/expressiveness bounds on E,H,D; the event detector may be regular but need not be fixed-point detection. These are research definitions, not a claim of official exclusive criteria. An existential event with a decidable reachability problem cannot encode arbitrary halting via effective E; a finite-time bounded simulation alone does not settle eventual event reachability.

## 3. Independent elementary comparison: leaf splitting without a controller

Consider the set of finite full binary trees with one leaf symbol L and constructor B. The sole contextual rule replaces L by B(L,L). Write Exp(t) for its reflexive-transitive descendants. For every tree t, Exp(L) is all finite full binary trees and
Exp(B(u,v))={B(u',v'): u' in Exp(u), v' in Exp(v)}.
The first equality follows by induction on the desired tree; the second by projecting each split to the appropriate child, and conversely interleaving any child traces.

Let A be a finite deterministic bottom-up tree automaton with leaf state q0, binary transition delta:Q×Q->Q, accepting set F. Compute the least subset P of Q containing q0 and closed under delta. Iteratively add delta(a,b) for a,b already in P; each strict iteration adds a state, so this terminates in at most |Q| strict iterations. Structural induction on trees and induction on the closure construction show P is exactly the set of automaton states of all finite trees.

Define possible(t) recursively by possible(L)=P and possible(B(u,v))={delta(a,b): a in possible(u), b in possible(v)}. The Exp identities and induction on t prove possible(t)={A.eval(t'): t' in Exp(t)}. Thus unrestricted leaf-split reachability to a regular event is decidable by checking possible(t) intersects F. This works for any finite deterministic automaton, not only the source's three-state detector. A nondeterministic bottom-up finite automaton may first be determinized.

Consequently no effective encoder and regular detector can make unrestricted existential leaf-split event reachability equivalent to arbitrary machine halting. For the particular three-state detector in monograph section 5.1, the claim is especially simple: any finite tree can reach acceptance by splitting its leftmost leaf sufficiently to give the root an internal left child (at most two splits; already accepted trees require none). The controlled halting equivalence from section 5.1 therefore cannot survive replacement of selected traces by unrestricted existential reachability. This is an independent elementary scope comparison, not a new disproof of S universality. It explains why selected versus unrestricted reachability must be kept separate and why a weak local rule plus a powerful selector can mask where the computation occurs.

## 4. Independent S event boundary

For pure S contraction ((S x)y)z -> (xz)(yz), the number of S leaves changes by |z|-1>=0, including in a context. Thus exact reachability to any fixed finite target t is decidable: if input size exceeds |t| reject, otherwise explore the finite graph of all closed S trees with at most |t| leaves, retaining contextual steps within that bound. Every path to t stays within the bound. Termination of this search follows from finiteness; it does not rely on absence of cycles. The same applies to any detector with an effectively bounded accepted leaf count, even under any computable fixed selector. A finite-state detector in general can accept infinitely many unbounded trees; its number of states alone does not bound accepted size. This observation therefore does NOT settle regular-event reachability for S.

## 5. Next concrete research

W0 identifies a genuine unresolved distinction: regular-event reachability for unrestricted pure S and regular-event reachability for standard fixed-order dynamics, without data-aware external controllers. Read Waldmann's full theorem/grammar and the competing monograph's fixed-order sections before any novelty claim. In W1 build an independent bounded exact rewrite engine and Lean syntax/step/leaf monotonicity; implement exact finite-target reachability and regular-event leaf-split decision as reference controls. W2 investigate whether a regular-event reachability decision algorithm extends from leaf splitting to some substantive class of S detectors or all detectors, or find an explicit fixed-order compiler. No full prize solution, no claimed official adjudication, no independent build of competing source. Continue one active target, preserving provenance.

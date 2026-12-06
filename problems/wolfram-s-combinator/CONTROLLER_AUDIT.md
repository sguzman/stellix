# W0 — Controller separation and exact simulation notions

## 2026-12-03 — pinned Forage409 CTS proof locally replayed

The public `main` ref still resolves to
`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`. At that exact revision, the full
`formal_program_free/program_free_cts.lean` module and imports
`phase_layout.lean` and `protected_opening.lean` compile in the local pinned
Lean 4.33.1 environment (exit status 0). The key audits are
`pfSelect_step_sound : [propext]`,
`cts_step_simulated_by_pfTrace : [propext, Quot.sound]`, and
`program_free_cts_halting_iff : [propext, Quot.sound]`; no
`sorryAx`/`trustCompiler`/`Classical.choice` appears in the build output.
Exact source digests and the command are in
`FORAGE409_V2_LOCAL_REPLAY.md`; the source and build log remain in the ignored
`.workspace/forage409-source-audit/` checkout.

The verified theorem is an exact CTS-to-selected-trace halting equivalence.
The selector is a fixed function of the bare term, but it performs a recursive
state scan (`pfReadState`), a data-dependent action calculation
(`pfDecideAction`), and redex-address selection (`pfSelectAddress`) before
each native S contraction. It is therefore not the fixed LO evaluator used by
B04. Program/input data are encoded in the tree, despite the selector having no
explicit CTS program or input parameters. Its term transitions are sound S
steps and the theorem is kernel-checked; the admissibility of this external
term-aware selector under the sponsor's auxiliary-computation caveat remains a
separate scope question. The same repository's trivial-rule separation result
is directly relevant to that caveat.

Attribution correction: the `L_i(X) -> S X (v_i X)` live-cell operation
quoted in the November 28 forum exchange is described by
Alexander/cinematicstrawberry for their distinct construction, not by
Forage409's `program_free_cts.lean`. Forage409 uses version-coded queue and
template records plus selected six/seven-contraction generator openings.
Do not conflate these two prior-art constructions.

This is a credible complete-solution candidate under the sponsor's weaker
selected-path interpretation, not evidence of committee acceptance. The
research breakthrough checkpoint now requires owner review of the controller
scope before the campaign resumes or any public claim/submission.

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
| Controlled selected trace | Stops(i) iff exists k with H(f^k(E(i))) | Forage409's program-free CTS theorem is now locally kernel-replayed from its pinned source; cstrawberry and the Forage TM theorem have not been replayed. Sponsor auxiliary-computation criterion remains unresolved. |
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

## 5. Historical W0 next research (superseded by the 2026-12-03 checkpoint)

At the initial W0 audit, the unresolved distinction was regular-event reachability for unrestricted pure S versus standard fixed-order dynamics. This program later advanced through local exact rewrite work to B04. The 2026-12-03 Forage409 source replay creates a candidate-solution scope checkpoint; the campaign is stopped for owner review as recorded in `STATE.md`, `RESEARCH_CAMPAIGN_LEDGER.md`, and `FORAGE409_V2_LOCAL_REPLAY.md`.


## 6. 2026-11-29 update — user-provided related projects

Pinned source review; no external code copied or executed, no claim of independent kernel replay or sponsor acceptance.

### Forage409, unchanged pinned source

- https://github.com/Forage409/pure-s-combinator-universality-lean4/tree/fd31dfb0f018e41fef08f6d5ddef6344a10d29b1 (same commit as sections 1–5).
- [Trivial-rule separation](https://github.com/Forage409/pure-s-combinator-universality-lean4/blob/fd31dfb0f018e41fef08f6d5ddef6344a10d29b1/formal_algebra/trivial_rule_separation.lean): source specifies a root-restarted finite walker inspecting only finite control, leaf label and parent direction, using a program table; the rewrite is leaf splitting and regular halt detector has three states. This reinforces that the broad controller class is not a sufficient test of intrinsic rule power. No contradiction between the selected-trace theorem and section 3's unrestricted leaf-split decidability.
- [Trust-zero declarations](https://github.com/Forage409/pure-s-combinator-universality-lean4/blob/fd31dfb0f018e41fef08f6d5ddef6344a10d29b1/TRUST_ZERO_SPEC_CHECK.lean): lists ten grand theorem suites and many smaller named results, including Q7, Q31, normalizability and head normalization. These are potentially useful literature leads, not verified novelty claims. Read individual definitions before importing any theorem statement.

### cstrawberry/Predictive Universe companion (new)

Pinned commit 47edfaa400209dee85837e032dec0620915004e5. Companion source root: https://github.com/cstrawberry/predictive-universe/tree/47edfaa400209dee85837e032dec0620915004e5/docs/paper/related/pure_s_universality . MIT repository. Read companion README, VERIFICATION.md and these exact theorem files:
- [RootResetHeadline.lean](https://github.com/cstrawberry/predictive-universe/blob/47edfaa400209dee85837e032dec0620915004e5/docs/paper/related/pure_s_universality/formalization/PureSFormal/RootResetHeadline.lean): HeadlineUniversality extends RootResetComputationUniversality and includes fixed regular halting on sourceTerm source sample, observer agreement and ordered finite chronology. This is a selected-trajectory theorem, not arbitrary reachable-term exclusion or all-maximal-path equivalence.
- [AutonomousObstruction.lean](https://github.com/cstrawberry/predictive-universe/blob/47edfaa400209dee85837e032dec0620915004e5/docs/paper/related/pure_s_universality/formalization/PureSFormal/AppendixF/AutonomousObstruction.lean): given a fixed infinite native path of a left component, a computable payload encoder and finite tree automaton, exact acceptance on every maximal path would decide the undecidable source predicate. Reason: hold the payload fixed while running the left component; its finite automaton state determines which of finitely many eventual-state answers applies. Table exists nonuniformly; no algorithm for constructing it from the infinite path is claimed. Clock corollary applies to specified architecture, not arbitrary encoders.
- [DecidablePathObstruction.lean](https://github.com/cstrawberry/predictive-universe/blob/47edfaa400209dee85837e032dec0620915004e5/docs/paper/related/pure_s_universality/formalization/PureSFormal/AppendixF/DecidablePathObstruction.lean): computable endpoint algorithm with a sound maximal-continuation answer and guaranteed reachable answered endpoint implies decidability under exact every-path semantics. Finite path search combines prior observations with endpoint answer. Important distinction: no guarantee for arbitrary regular events or arbitrary S inputs.
- AppendixF HeadInvariant.lean and HoldInvariant.lean: passive context and unique-redex path invariants; CarrierAvoidance.lean: tagged carrier configurations with an avoiding continuation. These are promising comparison points for Lemora's typed recurrence grammars. Only declarations and selected source read; full hypothesis matching remains to be done.
- VERIFICATION.md reports 1,239 modules, fresh leanchecker replay and scoped lean4lean replay, invalid-proof controls, public signature inventory. It also explicitly states the full padded universal encoder seed has not been materialized/executed, and separates formal all-input theorem from bounded runtime fixtures. Adopt exact signature/axiom ledger and negative controls as reproducibility practices, without copying their proof code or claiming their reported run as our independent result.

### Waldmann

User-provided ResearchGate abstract https://www.researchgate.net/publication/221220898_Normalization_of_S-terms_is_decidable ; DOI 10.1007/BFb0052367, RTA 1998 bibliographic record https://dblp.org/rec/conf/rta/Waldmann98.html ; extended journal article The Combinator S, Information and Computation 159 (2000), pp. 2–21, https://doi.org/10.1006/inco.2000.2874 (DOI cross-checked against the journal metadata; canonical article https://www.sciencedirect.com/science/article/pii/S0890540100928748). ResearchGate did not provide the full conference text. Abstract confirms rational tree-language decision procedure, already the starting point of Lemora's normalization automaton. It does not settle arbitrary regular-event reachability. Related full journal article and Dance of the Starlings should remain bibliography sources.

### Implication for our next campaign

Prioritize a stricter scope: unrestricted existential regular-event reachability and ordinary fixed-address strategies; additionally keep a separate all-maximal-path exactness track informed by Appendix F. For any fixed regular target, positive finite path search is semidecidable; sound effectively enumerable negative certificates for all negative inputs would make the event problem decidable by dovetailing. Under exact all-maximal-path semantics, a single certified avoiding maximal continuation suffices as a negative witness (provided the prefix itself avoids the event), even when other paths are difficult to characterize. These observations are elementary independent consequences of the definitions; do not conflate them with a universal theorem for S. Lemora's origin-protection invariant is about a marked applied-hole observation, not an arbitrary regular target. Transfer to general regular target or the companion's carrier architecture requires explicit hypothesis mapping. Finite classification at size 14 is evidence for that narrower marked property only. Current priority remains completing verification of frontier14, then compare target/architecture hypotheses before further enumeration.

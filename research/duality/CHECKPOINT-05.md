# Checkpoint 05 — shared runtime dispatcher and exact-cycle obstruction

Date: 2026-12-11 UTC. Branch-only coordinator research; paper proofs and finite independent checks, not Lean-checked or novelty claims.

## D03.6. Shared bit-dependent dispatcher

Let B=S S, C=S B, and encode an input bit as z=S (0) or z=B (1). Define G(z)=S S C z, applied to independently supplied continuations x,y and arbitrary appended suffix H. This is a single expression schema with a bit parameter, not a decision tree with the output preselected by the host. The first native head contraction computes an arity-two control form S z (C z). It does not have to reduce to literal S or SS, which would be impossible nontrivially by leaf count/head arity. The bit itself is still supplied in the initial input, not produced by an earlier computation.

Write D=C z, W=(x (D x)) y, and, for z=B, V=(x (B x)) y. All applications associate left. The following exact head-prefix paths preserve the entire arbitrary suffix H. All sources have head S and at least three spine arguments, so the saturated prefix is always the forced strict LO redex, independent of reductions inside x,y,H.

For z=S (0):

    G(S) x y
    -> S S D x y
    -> S x (D x) y
    -> x y ((D x) y).

Exactly 3 contractions. For z=B (1), D=S B B:

    G(B) x y
    -> S B D x y
    -> B x (D x) y
    -> S (D x) (x (D x)) y
    -> D x y W
    -> B x (B x) y W
    -> S (B x) (x (B x)) y W
    -> B x y V W
    -> S y (x y) V W
    -> y V ((x y) V) W.

Exactly 9 contractions. The last five steps are a specialization of the small head-dispatch pattern; the already verified A01 tower discriminator is more general in its zero/positive input family. We do not claim this as new general runtime control.

If x,y are distinct inert markers, the final heads are exactly x and y, respectively, and no previous state has a marker head. For arbitrary closed payloads p,q use x=S C (S p), y=S C (S q). Define a new observer D_tag(t): the S-headed left spine has at least three arguments, first argument exactly C, second exactly S a (one argument); decode a. This is a fixed regular tree predicate (fixed prefix plus arbitrary suffix) and simple subtree extraction. Do not reuse checkpoint 04's observer unchanged: G(S) x y would falsely match its earlier leaf tag. At the initial state and all pre-endpoint states above the first spine argument is either S, B, an encoding x/y of arity two, D x of arity three, or B x of arity two. None equals C (arity one, different from B). At the endpoint, the selected x/y has first argument C, second S p/S q and at least one additional argument. Hence the first observation occurs at exactly step 3 or 9, decoding p or q. This also holds for any closed continuation x,y in that leaf grammar, including reducible p,q and H.

The result is a common data-dependent dispatcher with computed control shape and uniform first-hit output. It does not generate the input bit from a previously selected payload, and its extra argument lists differ by branch. To reuse it in a machine one needs a common re-entry grammar able to accept these differing lists, extract/update the live state, and generate the next bit under strict LO. This is the same substantive gap already pursued by B06; the current result is a small alternative front-end, not a new universal architecture. Park further dispatcher synthesis unless a new re-entry invariant or specific agent request justifies it.

## D02.6. Exact-cycle obstruction for native S

For a finite binary application tree t (closed or with inert marker leaves), let N(t) count all leaves, and P(t) sum their depths from the root. In any contextual S contraction with third argument z, N increases by N(z)-1, always nonnegative. If N(z)=1, the redex has equal size before and after, and the local change in P is -N(x): before the depths of S,x,y,z are 3,3,2,1 respectively (plus internal leaf depths); after the depths of x,z,y,z are 2,2,2,2. The constant contribution from S and z is 4 on each side and y's contribution is unchanged; x's depth decreases by one per leaf. Since the replaced subtree has equal size, its context contributes no additional change to global P. Thus P strictly decreases when N is unchanged.

Consequences:
- The lexicographic pair (N,-P) strictly increases at every S step. This is an anti-cycle measure, not a global termination measure (N may grow unbounded).
- No nonempty native reduction path returns to its exact original tree, closed or open.
- Every infinite native path has unbounded leaf count: if N were bounded, it would eventually stabilize and nonnegative P would decrease forever.
- In particular an exact representation-level bit toggle F0 ->+ F1 ->+ F0 cannot exist as a native rewrite loop. A semantic toggle with growing history, changing representation, or a quotient can still exist. This does not prohibit computational loops in an encoded machine.

This proof is elementary and may be standard; it is useful as a screening constraint, not a novelty assertion. It provides no additional direct obstruction to the B06 increment grammar, which grows.

## D05. Actual checks

Executed a small deterministic JavaScript tree interpreter in the chat tool sandbox. Closed payloads were all 23 ordered S trees through five leaves. Crossed all 529 ordered pairs with four suffix lists (empty, [S], [SSSS], [SS,SSSS]) and both bit values: 4,232 runs and 25,392 native contractions. Checked exact symbolic successors, prefix address inside the active expression, no prior D_tag hit, correct endpoint extraction. Zero failures. Also checked the N/P change formula on every contextual redex of the same 23 closed trees (six contextual redex instances, zero failures); this small check is corroboration only, not the proof.

## D06. Overlap review and stop decision

Read current remote constructive mailbox (blob 6c4574a1043a22fcaee879e91c3de47bde8a68e5) and negative mailbox (blob ea79774be474700cf1512bc549b5b0ee0913f9cb) without editing their branches. The constructive reply to N-Q001 reports Lean-checked B-growth boundary disjointness and F3 state 3 for growth endpoints and the counter grammar; the negative review confirms its F3 core exclusion does not apply to these sources. C-Q001 remains open for an invariant on intermediate strict-LO return states. Neither mailbox claims a reusable return. These are peer-reported results, not independently replayed here.

Our ordered-copy invariant concerns inert markers, so it cannot separate these closed endpoint trees without an explicitly justified lifting to labelled templates. The noninterference boundary and anti-cycle measure constrain architecture choices but do not solve C-Q001. Our finite branching and shared dispatch are less ambitious than A01/B06. A nonduplicative contribution now is the scoped ordered-segment obstruction and dual cost theorem, plus clear re-entry constraints; further pursuing general machine control would duplicate B06. Prepare the owner-review handoff and stop this exploratory iteration sequence rather than start a second constructive campaign. No external communication, agent notification, main integration, or heavy computation. Lean verification and exhaustive novelty review remain unavailable.

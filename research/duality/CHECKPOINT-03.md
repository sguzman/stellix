# Checkpoint 03 — archive activation and exact suffix boundary

Date: 2026-12-11 UTC. Branch-only coordinator research. D03/D04/D05. Paper derivations and bounded checks; no Lean verification or novelty claim.

## D03.2. The one-shot observer is not a passive archive interface

Recall D03.1: U(p)=S S p, X(p)=S U(p), and the common output pattern is O(p,h)=S U(p) S h. For the left selector h=X(q) S. For the right selector, with selected q, h=(X(p) X(q)) S. Here p,h can in fact be arbitrary closed S terms.

The next three native strict leftmost-outermost (LO) contractions are forced:

    O(p,h) = S (S S p) S h
    -> (S S p) h (S h)                  [root]
    -> S h (p h) (S h)                  [left child]
    -> (h (S h)) ((p h) (S h))          [root]

The second source has four arguments on its S-headed spine, so its left child is the saturated prefix. Each of these steps is independent of redexes inside p or h. The third output has h as its leftmost application prefix, not p. In terms of occurrences, the archive h is copied in the very first follow-on contraction, and the third step places an archive occurrence in function position. Thus the output format is *not* an operationally passive archive interface, even for a single continuation of the same LO run.

This is a scoped obstruction, not a proof that no encoding can implement K. The first-hit result of checkpoint 02 remains valid; the three-step trace merely rules out interpreting its observer boundary as a reusable active-data/passive-garbage interface without additional machinery. The two flag outputs also have different archive layouts. For the present experiment, park O as a compositional architecture; retain it as a one-shot baseline. Revisit only with a different continuation wrapper or a proved invariant that allows this exact archive activation without altering computational semantics.

## D03.3. Exact boundary rule for appended archives

Definitions: a(t) is the number of arguments on the left spine of a closed pure-S term, so t=S t1 ... t_a. Every closed term has head S. Let F be a closed active term, H1,...,Hk closed terms (k>=1), and E(F,H)=F H1 ... Hk. Treat the appended arguments as distinguished occurrences, not just their values; copying an argument or reducing inside it is interaction even if syntactic coincidence could obscure it.

One-step theorem. The strict LO redex in E has precisely the following cases:

1. If a(F)>=3, the unique head redex is within F, and the next term is E(F',H), where F' is the strict LO successor of F. Address in E is L^k followed by the address in F.
2. If a(F)<=2 and a(F)+k>=3, set j=3-a(F). The saturated prefix F H1 ... Hj is the unique head redex in E, at address L^(k-j). It is the first LO redex, even if F or an earlier argument has a reducible proper subtree. Let its three S arguments be x,y,z, where z=Hj. The successor is (x z)(y z) H_(j+1) ... Hk. This consumes the first j external slots into the redex and duplicates the jth; later slots are preserved verbatim.
3. If a(F)+k<3, there is no head redex in E. The next LO redex, if any, is first inside F if F is reducible, otherwise inside the earliest reducible appended argument. If none is reducible, E is normal.

Proof: the left spine of E concatenates the spine of F with the k external arguments. Exactly the prefix with three spine arguments is a native head redex when there are at least three arguments. Every other redex either lies in a disjoint right subtree or inside that prefix. Preorder root/left/right visits the head prefix first. If there are fewer than three spine arguments no spine node is a redex, and preorder reduces F before entering successive external arguments. This proves the classification and address formula.

Consequences:
- A length-m LO trace of F lifts to a trace of E with all k slots untouched (every step rooted strictly inside the occurrence F, including its own root) iff for every source F_i along those m steps either a(F_i)>=3 or a(F_i)+k<3. The latter still requires F_i reducible, as assumed by the trace. Necessity follows by case 2; sufficiency by cases 1 and 3 and induction. No condition is needed on the final endpoint until a further step is requested.
- If the active trace is an infinite head reduction, every source has a>=3. Every finite appended suffix is protected indefinitely, and the active trace is completely independent of its contents.
- Such an entirely protected suffix cannot itself be a readable or writable register: the active prefix evolution has no dependence on its contents, and its distinguished occurrences are unchanged. This is an operational noninterference statement about the native active trace, not about an external observer of the whole term. It does not rule out active registers inside F, deliberately consumed history, or other encodings.
- In case 2 the later untouched arguments may remain passive. Thus any design using history as a suffix has a precise activation boundary, not a guarantee of global protection merely because some finite macro preserved the suffix.

Corollary (head arity barrier). For arbitrary contextual S reduction of a closed term, once a(t)>=2 it never falls below 2. Off-spine contraction preserves a. A spine contraction with remaining suffix of length ell replaces the first three arguments x,y,z by spineArgs(x) ++ [z,y z], then that suffix; new a=a(x)+2+ell>=2. Consequently after any head contraction, a subsequent head-normal boundary necessarily has arity exactly 2. For a nonempty suffix, that boundary immediately consumes its first slot at the next native head step (case 2, j=1). This is a constraint on attaching a fresh archive to a completed head computation, not a bound on arbitrary machine encodings.

## D05. Prior-art reconciliation and overlap

Read Barendregt, Endrullis, Klop, Waldmann, Dance of the Starlings, appendix A.4 (printed pp. 38–39), https://www.cs.ru.nl/~henk/BEKW.pdf, including visual inspection of printed p.39. It already gives the unique saturated head-prefix characterization, head normal forms of arity 0/1/2, the root stability criterion and Example 44 (an inert outer application around an infinite head reduction). The boundary and noninterference consequences here are direct applications of this known head theory, not new foundational claims. The paper's footnote 7 qualifies its decidability discussion by the then-unverified automaton; no new decidability claim is made here. Waldmann top termination and normalization results are also known. Review of the ordered-word theorem against prior art remains incomplete.

Read inherited B06_ARCHIVE_DISPATCH.md (blob 36372798a1fe45ca4c182a55fee7d7c12541af3d) and A01Selector.lean (blob c8a6c0bc46e204feef9b3fe9b0bbbf50277545dd), specifically their spine arity, LO root-priority, arbitrary suffix, and passive-register discussions. These already contain sufficient-condition suffix-lifting lemmas and many exact macro traces. D03.3 is an explicit necessary-and-sufficient boundary formulation to use when reviewing a proposed macro. Do not duplicate those lemmas or treat passive suffixes as a new invention. D03.2 is specific to our D03.1 example.

## Actual bounded verification

Used a small deterministic recursive tree interpreter in the chat tool sandbox (no local PC, no npm, no dependency installs). The interpreter computes the exact left spine, tests a root redex for head S and arity exactly 3, then recurses left before right. It returns the term and redex address or null. Closed trees are generated recursively by all ordered binary splits of leaf count, with one S leaf as base.

- Boundary theorem for k=1: all 65 closed trees F through six leaves crossed with all 9 H through four leaves, 585 cases. Compared exact successor and address against the case formula, including normal terms: 198 boundary contractions, 225 internal contractions, 18 archive contractions, 144 normal cases, zero mismatches.
- Arity barrier: 27 reducible F in the same 65-tree domain, zero violations for one-step strict LO. This is only bounded corroboration of the arbitrary-context proof.
- Forced archive activation: all 9 p through four leaves crossed with all 65 h through six leaves, 585 pairs, 1,755 exact steps. Compared each successor and address (root, L, root) with D03.2; zero mismatches. The actual test does not cover k>1; its generalization is paper proof only.

No Lean check was performed, and no remote CI was triggered. The results are mathematical arguments with finite corroboration.

## Next

Explore a different dual-selector interface that puts branch-specific history inside an active configuration rather than treating the D03.1 output as a passive suffix. Seek a common re-entry grammar with exact native reductions, fixed readout and at least two successive selector invocations without external re-encoding. Keep D02.5 as a necessary screening test; do not infer actual term reachability from its word abstraction. If no reasonable construction emerges, provide a precise obstruction/park condition and prepare the scoped D06 handoff. No notification until owner approval.

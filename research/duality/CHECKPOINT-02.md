# Checkpoint 02 — ordered copying and complementary first-hit selectors

Date: 2026-12-11 UTC. Branch-only research. This checkpoint advances D02/D03/D04/D05, without modifying any agent branch or notifying the agents. Paper proofs and bounded independent checks below are not Lean proofs and carry no novelty claim.

## Audit of checkpoint 01

Re-derived D02.1/D02.2 and D02.3 from contextual S rewriting. In D02.4 the first external redex of T x1 ... xn necessarily has a marker as its third argument. For j=1 or 2, after spending the one-copy budget the newly formed (a xj)(b xj) and all outer suffix applications cannot contract, as the respective third arguments contain markers. Only internal reductions of the residual closed terms a,b are possible; at least one retains S forever. For j=3 the prefix forces T'=S, and nondecreasing closed leaf count implies T=S. This closes the shape-preservation reasoning in the written proof. The exactly-one-copy theorem remains an informal proof, not a universal-computation obstruction.

Correction/precision: a *shared* closed S-only input layout with inert marker word x y H can satisfy the previously suggested shadow-tail word examples, but compatibility of words alone cannot give an S reduction. The strengthened criterion below is strictly stronger than separate subsequence and last-occurrence tests.

## D02.5 — exact abstract word-copy reachability

For any finite word w over inert markers, define a distinguished last occurrence of each distinct symbol. Write its unique decomposition

    w = B1 a1 B2 a2 ... Bk ak

where a1,...,ak are those distinguished last occurrences in order, and Bi is the possibly empty segment between consecutive distinguished occurrences (before a1 for i=1). Empty word has k=0. Every occurrence inside Bi must have its distinguished last occurrence at ai or later.

Define the relaxed copy relation w => w' by choosing an existing letter at position j and inserting an identical letter immediately before any position i<=j (0-based). It never deletes/replaces symbols. Equivalently it copies a single letter toward the left; adjacent copies allowed. Contextual S contractions project to a finite sequence of these copies: P A B C Q -> P A C B C Q, copying the letters of the final C in order to the earlier insertion site. C empty gives reflexivity. This is a relaxation, not an exact term reduction abstraction.

Theorem: for finite words w,v, w =>* v iff
  (i) both have the same ordered list a1,...,ak of last occurrences, and
  (ii) each old segment Bi is a subsequence of its corresponding new segment Di in v = D1 a1 ... Dk ak.

Necessity: insertion always has a later identical source occurrence, so the distinguished last-occurrence tokens of all letters remain the *same physical tokens*. Track the original letters under insertions; each stays between the same two distinguished boundaries. The projected subsequence condition holds per segment, not merely globally.

Sufficiency: embed Bi into Di for each i using subsequence witnesses; match the distinguished occurrences exactly. This gives a marked embedding of w into v preserving all last occurrences. Delete the unmarked letters of v one at a time. Every deleted letter has its retained distinguished occurrence strictly to its right, so each deletion is a legal reverse copy; after deleting all unmarked letters the result is w. Reverse the deletion sequence. This also covers empty words: identical last-occurrence list forces both empty.

Corollary: every native S path satisfies (i) and (ii), with arbitrary reduction order. In particular w=abb cannot reach v=abab: the last-occurrence list is ab and abb is a subsequence of abab, but the segment between the last a and last b has shrunk from b to empty. This separates the new test from checkpoint 01. The criterion is decidable by scanning last positions, then subsequence checking each segment. It describes the exact abstraction only; actual S terms can impose substantially stronger restrictions.

Interpretation: the marked last occurrence of a variable acts as a persistent ordered boundary. A dual selector cannot arbitrarily rearrange the retained history, even when copies make global subsequence and last order agree. Closed terms have no inert marker word; application to a concrete B06/B10 encoding requires a proved interpretation that transports these markers.

## D03.1 — exact one-shot complementary selectors

Write application left-associatively; let X,Y,Z be arbitrary terms. Two pure-S flags, F_L=S and F_R=(S S), give the following *native strict LO* prefixes:

    S X Y Z       -> (X Z)(Y Z)
    (S S) X Y Z   -> S Y (X Y) Z -> (Y Z)((X Y) Z)

First path contracts the root. Second path contracts the saturated prefix at address L (root not a redex), then root. These are forced by strict LO and require no assumption about internal reducibility of X,Y,Z. For inert markers, they select different head markers while keeping both operands. They do not literally realize K or KI.

### Pure closed data and a common first-hit readout

For arbitrary closed pure-S payloads p,q, set U(p)=S S p and X(p)=S U(p). Take Z=S. Both inputs are closed, with a flag encoded in their initial head:
    I_L(p,q) = S X(p) X(q) S
    I_R(p,q) = (S S) X(p) X(q) S.

Define the fixed observation predicate D(t): the root left spine is exactly S u S h (three arguments), and u is exactly S S a (two arguments, first S), with a,h arbitrary closed trees. Equivalently the finite tree pattern app(app(app(S,app(app(S,S),a)),S),h). On D, decode the subtree a. This is a fixed regular tree predicate and a fixed-address subtree extraction; it neither interprets a program nor searches for the selected payload.

The left output is S U(p) S (X(q) S). The right output is S U(q) S ((X(p) X(q)) S). Both satisfy D with decoded p or q, respectively. Neither input satisfies D: the left first argument X(p) has exactly one spine argument instead of two, and the right input has four spine arguments. The right intermediate S X(q) (X(p) X(q)) S has first argument of arity one, so also fails D. Thus the first D hit is exactly step 1 or 2 for any closed p,q, independent of their reductions. Both preserve all original payload occurrences; archive shapes differ.

This is a valid uniform one-shot first-hit selector for arbitrary closed payloads, not a reusable internally controlled K simulation. The flag is supplied as part of the input, not computed. The observer does not prevent the next native reduction: both outputs are themselves saturated S redexes. An external process that reads the endpoint and builds the next selector would be an external controller, not native simulation. No claim of closure, protected inactive archive, arbitrary program composition, or absence of subsequent false hits. Next investigate whether output archives can be made passive in a common invariant grammar and whether a selector can feed another instruction without external intervention.

## D04 — classification implications

- Literal K/KI and linear argument permutation: excluded by D02.
- S-like single-duplication exact rules: rigidity D02.4 restricts to S.
- Whole-tree mirror: conjugates native LO to mirror rightmost-outermost; cannot be assumed a native operator.
- Directional copying abstraction: D02.5 makes asymmetry explicit; full reversal would invert left-copy into right-copy.
- Complementary head selection: D03.1 survives the obstructions only through different nonlinear residual layouts and a fixed observation contract.

## D05 — inherited overlap and literature

Read pinned A01Selector.lean (blob c8a6c0bc46e204feef9b3fe9b0bbbf50277545dd), PROTECTED_SKELETONS.md (d6e854af3f4b6010ea4a2785d246cbdbc657ed8a), REGULAR_SEPARATORS.md (0740729c71ffb53f415bee6774f6c0021ddab249), RESEARCH_PORTFOLIO.md (1c1ee0bae8b13f62e1f3ffbefddae6e8c9d4d569) from the branch base. A01 already proves a much richer native tower discriminator with quantified zero/positive branches; A02 already targets calling convention, and W2 treats protected symbolic skeletons. D03.1 is deliberately only a small dual-selector illustration and baseline, not a claimed advance over A01/A02. Its fixed closed-data readout is useful as a precise comparison target. No corresponding ordered-segment theorem located in this limited overlap review; further check needed. A01_SELECTOR.md was not found; use the existing Lean source and portfolio instead.

Public sources checked this turn: Bimbo's mirror-dual systems abstract (https://www.researchgate.net/publication/220298123_Investigation_into_Combinatory_Systems_with_Dual_Combinators), bibliographic year 2000 confirmed at https://philpapers.org/s/Katalin%20Bimbo; Church-Rosser paper abstract describes mixed ordinary/dual redex overlap. Wolfram's challenge announcement explicitly requires suitable encoder/detector/decoder: https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/. A separate literature lead is Barendregt et al.'s S-term discussion https://www.cs.ru.nl/~henk/BEKW.pdf (search excerpt identifies variable-tail terms and top termination); full text not yet reviewed. Do not claim novelty based on abstracts.

## Bounded computational cross-check (actual execution)

Executed a small deterministic independent JavaScript check in the chat tool sandbox (not on the owner's PC; no dependency install, no npm, no repository JS runtime added). Replay specification below, sufficient to reproduce the loops in any language. This is independent finite corroboration, not Lean or Rust verification.

Word test: enumerate all nonempty binary words of lengths 1..5 as sources (62) and all lengths 1..7 as targets (254). For each source BFS the abstract left-copy relation up to length 7, using j=0..len-1, i=0..j, insert s[j] before i, deduplicate words. Compare membership with theorem predicate, constructed by taking distinct symbols in reverse scanning order then reversing that list, splitting at each symbol's last index, and checking subsequences of corresponding segments. Actual: 15,748 pairs, 2,258 reachable pairs including reflexive, 0 mismatches.

Selector test: enumerate all closed pure-S binary trees of leaf counts 1..5 recursively by every ordered split; 23 terms. For all 529 ordered pairs p,q, use independent recursive strict-LO root/left/right interpreter: contract root if its left spine is headed by S and has exactly 3 arguments, else try left child, then right. Check D fails on both sources and right intermediate; after 1 left and 2 right steps verify decoded payload equals p and q, respectively. Actual: 1,058 selector cases, zero failed pairs. No higher census or local machine use.

Next: compare full prior-art open-term invariants and protected-tail constructions; derive a compositional selector grammar or a rigorous boundary obstruction; formalize the ordered-word result if a compatible compiler is available. Lean and Rust are not installed in the current execution container (command lookup returned no paths); do not request owner's local resources or inflate scope merely to get a check. Handoff remains deferred.

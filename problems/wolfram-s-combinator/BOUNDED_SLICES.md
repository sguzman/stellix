# W2-B — Complete bounded-slice event reachability

2026-11-28 UTC. A restricted exact decision procedure for some infinite regular detectors, not a general decidability theorem. Builds on REGULAR_SEPARATORS.md. Related prior art: Felgenhauer–Thiemann, Reachability, confluence, and termination analysis with state-compatible automata (2017), indexed abstract; general automata-based reachability methods are established. No novelty claim.

## 1. Exact finiteness and size bound for regular tree languages

For a deterministic finite tree algebra compute the realizable states P as before. For every transition d(a,b)=q with a,b in P, put a production q -> B(a,b); the leaf state also has a leaf production. Starting from realizable accepting states, follow the directed dependency edges q -> a and q -> b. A reachable directed cycle implies infinitely many accepted trees: each edge can be realized as a nonempty one-hole context with a realizable sibling. Composing along the cycle yields a context mapping a state to itself and adding at least one leaf. Iterate it inside an accepting context obtained from the reachability path, using any tree realizing the cycle state. The accepted leaf sizes are unbounded. Conversely, in the absence of reachable cycles, every accepting derivation has a path of at most |P| states; height and leaf count are bounded, so the accepted language is finite. The exact maximum leaf count is obtained in reverse dependency order: take the maximum of 1 for a leaf production and m(a)+m(b) for each binary production. Empty language has maximum zero. The Rust routine checks for cycles by DFS and uses checked arithmetic; size overflow is reported, never an incorrect finite bound.

## 2. Invariant slicing theorem

Let I be a regular forward-closed language containing input t, and H a regular detector. I's closure is decidable by the exact one-step saturation from W2-A. If either I intersect H or I minus H is finite, unrestricted reachability of H from t is decidable. This can apply when H AND its complement are infinite globally.

Case A: I intersect H is finite, with maximum accepted leaf count M (computed by deterministic product and section 1). If t is larger than M, no event is reachable by leaf monotonicity. Otherwise enumerate the finite graph of descendants of size at most M, testing H at every visited node. An edge to a larger term cannot lead to an event; discard it. Exhaustion proves nonreachability.

Case B: I minus H is finite, with maximum leaf count M. Check the initial event. If absent, enumerate descendants within the bound, stopping on any H hit. Any edge to a term larger than M must be a hit, because all descendants remain in I and no safe term is larger than M. Thus the edge alone certifies existence, without allocating the oversized tree. If the finite exploration exhausts without a hit, H is unreachable. No assumption of normalization, acyclicity, or termination of S is required.

In either negative case there is an explicit regular inductive separator. In case A take the union of the finitely many visited terms and the regular language I intersect {size > M}. It is forward closed: any step out of the finite visited set either stays in the explored graph or crosses the size bound; the large-size part stays in I and above M. It excludes H by the slice assumption. In case B the finitely many visited terms themselves form a forward-closed separator. Finite tree languages and size thresholds are regular.

## 3. Concrete infinite detector examples

Define spine(S)=0 and spine(App(l,r))=spine(l)+1. Whenever spine(t)<3, one contextual S step preserves spine: a root contraction is impossible; a right step does not affect the left spine, and a left step preserves the smaller spine by induction. Hence the language I of spine exactly one is regular and forward closed. It contains S applied to any argument, including nonnormalizing arguments. Lean drafts formalize one-step and multistep preservation.

Example A: H is the union of the terms of spine at least three and the terms of exactly two leaves. H is infinite and its complement is infinite. In I it is the singleton S S. From any input of spine one with more than two leaves, nonreachability follows exactly. This is a genuinely infinite detector reduced to a finite target slice.

Example B: H is the set of spine-one trees with at least seven leaves. Both H and its complement are infinite. Inside I the safe slice has maximum six leaves. The input S applied to S S S (S S) has six leaves; its inner contraction has seven leaves and is a certified crossing event. The algorithm also works when the input is nonnormalizing, without needing to decide that property first.

The two cases are sufficient, not necessary. An invariant where both slices are infinite yields unknown, not an undecidability claim. The new implementation checks the invariant and initial membership, distinguishes state-budget exhaustion, and returns None for a non-applicable invariant. No general separator-completeness theorem follows. New four Rust tests and two Lean drafts, pending CI. Next seek an invariant family that yields a bounded slice for a broad detector class, or construct a concrete negative instance outside regular separators using a rigorously characterized infinite orbit. Avoid treating finite search failure as an impossibility. No novelty or prize claim.

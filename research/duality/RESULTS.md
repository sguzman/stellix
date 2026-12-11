# Initial mathematical dossier

Status: informal paper proofs, not Lean-checked, not a novelty claim. All variables below are inert, pairwise distinct atoms when used as test markers, not primitive combinators. The only native rule is (((S a) b) c) -> ((a c) (b c)), closed under application contexts. Reduction can be arbitrary unless specified. Consequently universal statements about all reductions also constrain strict LO. A closed pure-S term uses only S leaves and application.

## D01. Three different notions of duality

1. Argument/branch transformation. K_L x y -> x and K_R x y -> y (KI in ordinary SK). Candidate S_swap x y z -> (y z)(x z), and S_rev x y z -> (z x)(z y). These are target rules, not native S primitives. Input-slot permutation can change what counts as an instance; do not conflate it with a tree mirror.
2. Global tree mirror M(S)=S, M(v)=v, M(a b)=M(b) M(a). M is involutive. Mirroring the S rule gives the distinct right-applied system z (y (x S)) -> ((z y)(z x)), with variables renamed after mirroring. Each redex occurrence at address p maps to the mirrored address (left/right swapped), and plugging a context commutes with mirroring the context. Thus t ->_S u iff M(t) ->_mirror M(u), and likewise finite paths. Strict leftmost-outermost becomes rightmost-outermost with preorder traversal prioritizing right children. This is a conjugacy between systems, not an automorphism of native S. A mixed system containing both rules is a changed challenge.
3. Converse rewrite: ((a c)(b c)) -> (((S a)b)c). This is the converse relation of S, with equality of the two c subtrees as a matching obligation. It is neither the mirror nor an available native rule. It need not be deterministic on a whole tree.

## D02. Native ordered-variable obstructions

For a term t let w(t) be the left-to-right leaf word after deleting all S leaves. For each marker v let n_v(t) count its occurrences. Define L(w) by keeping only each symbol's last occurrence, retaining their order (e.g. L(xzyz)=xyz).

Lemma D02.1 (monotonic word and counts). In one S step, w(t) is a subsequence of w(u). At the redex, the old word ABC becomes ACBC; choose A, B, final C. In a context the word is P ABC Q -> P ACBC Q. Thus all n_v are nondecreasing; exactly n_v(c) new copies of v appear in a redex with third argument c. By induction these hold along finite reductions.

Lemma D02.2 (last-occurrence order invariant). L(w(t))=L(w(u)). In P A C B C Q the inserted C has every occurrence shadowed by the later identical C. Delete the inserted C without changing last occurrences of any symbol or their relative order. What remains is P A B C Q. This works even if A,B,C,P,Q overlap in symbols. Induct along any path. Hence the entire ordered list of distinct surviving markers is invariant.

Lemma D02.3 (rightmost leaf and right-spine length). Let r(atom)=0 and r(a b)=1+r(b). In a redex, rightmost leaf is inherited from c before and after; r changes from 1+r(c) to 2+r(c). Under a context, r increases by exactly one if the redex address lies on the global all-right spine (including root), and otherwise is unchanged. Thus rightmost leaf is preserved even for closed terms; r is nondecreasing. For a closed S redex, total leaf count changes by |c|-1 >= 0, so a closed pure-S term reducing to S must be S itself.

Corollaries: no closed T realizes T x y ->* x or ->* y for arbitrary arguments, even unrestricted, by counts. No T realizes T x y z ->* (y z)(x z), since L(xyz)=xyz but L(yzxz)=yxz. Likewise no T realizes (z x)(z y), whose last-occurrence order is xzy. Also no literal swap C x y z -> x z y. These are syntactic reduction claims with opaque markers, not claims about arbitrary observational equivalence or encodings.

## D02.4. Minimal-duplication rigidity (stronger than the order test)

Theorem (paper proof). Let T be closed pure S, and x1,...,xn distinct inert atoms, n>=1. Suppose T x1 ... xn ->* U, U contains no S, every xi occurs at least once, and U contains at most n+1 leaves. Then n>=3, T=S, and U is precisely ((x1 x3)(x2 x3)) x4 ... xn (left-associative). There is exactly one variable-containing redex contraction, and the result is normal. In particular the linear case with n leaves is impossible.

Proof. Until the first contraction outside the closed T subtree, the state has form T' x1 ... xn with T' closed and T ->* T'. Every redex outside T' is a saturated prefix ending at some xj (a variable leaf cannot itself reduce). Its third argument is exactly xj; contracting it adds one occurrence of xj. No finite reduction entirely inside T can produce S-free output, since a nonempty closed pure-S tree still has S leaves. Thus this first external contraction exists and spends the entire extra-marker budget. All future contractions must have marker-free third arguments by D02.1.

At that first redex write its source S a b xj.
- j>3 cannot be a root redex at this prefix: its left spine already has j applications, while an exact S redex has three.
- j=1 or j=2: at least one of a,b is a closed pure-S term (when j=1 both are, when j=2 a is closed and b=x1). The contracted prefix is (a xj)(b xj), followed by x_{j+1},...,xn. No further contraction at an outer application boundary is possible: its third argument would be a later marker, or b xj, or xj at either immediate branch boundary. The only possible contractions are internal to closed a/b, and those cannot remove their final S leaf. More formally the shape of this prefix and later applications is preserved by every marker-budget-respecting contraction, by induction on subsequent steps. So the S-free goal is impossible.
- j=3: exact head shape forces T'=S, a=x1,b=x2. The whole term after the step is ((x1 x3)(x2 x3)) x4 ... xn, contains no S and is normal. Since closed leaf count is nondecreasing, T'=S forces T=S.

This proves the theorem. Note that the condition on U being S-free is essential. Archives/encodings can retain S and arbitrarily many copies; this theorem is not a universality obstruction. It also excludes all other ternary S-like rules whose RHS is a four-leaf tree with one duplicated variable, not only the two proposed duals. Future audit: compare against prior-art pure-S open-term characterizations and formalize only if not redundant.

## D03. Consequences for encoded selectors

A naive uniform archive with literal marker word x y H (where H is an inert marker, or disjoint history) cannot reach a right-selector output with last-occurrence order y x H. In fact if a linear slot layout E(a,b,H) uses each distinct opaque slot exactly once, then E(x,y,H) and E(y,x,H) have different L words, regardless of tree shape. Therefore no native pure-S reduction between these two layouts is possible. The same fixed encoding cannot provide both complementary projections merely by swapping active/inactive slots, if that requires these incompatible last-occurrence orders.

Potential escape: use a fixed protected/shadow tail containing copies of x and y in a canonical order; define active readout separately so both output layouts can share L, e.g. schematic marker words x y x y H and y x x y H. This only satisfies the order constraint, not the whole subsequence constraint, multiplicity, right-spine or operational constraints. For a common source with marker word x y H, both words contain it as a subsequence; if the actual input contains more copies, recheck the condition. The tail must remain physically present and operationally protected under native strict LO; it is not enough to declare it ignored by a universal decoder.

Next goal: specify a uniform input grammar, two selectors controlled by a finite encoded flag, a fixed finite/regular readout, common output grammar with canonical shadow tail, exact LO traces and closure under repeated composition. Separate single-operation witnesses from arbitrary SK interpreter. If selector inputs/flags are different, state each source invariant separately; do not treat a literal role-swap obstruction as a theorem about all encodings.

No Lean, Rust, or external replay was performed for this dossier; these are explicit symbolic arguments to audit.

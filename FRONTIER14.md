# W2-CL — Fourteen-leaf frontier

## Exact finite sweep

<badge color="success">Exhaustive enumeration completed</badge>

- Pure binary S-trees: **742,900** (Catalan number \(C_{13}\)).
- Divergent erasures under the pinned normalization automaton: **477,885**.
- Single-origin markings examined: **6,690,390**.
- Explicitly exposed: **6,317,434**.
- Certified by the current regular compositional certificate: **372,773**.
- Rescued by head-first reachability at node caps 8, 32, 128 and leaf cap 512: **0**.
- Remaining unknown: **183**.

Unknown origin histogram (zero-based preorder leaf position):

| Origin | Unknowns |
|---:|---:|
| 11 | 2 |
| 12 | 26 |
| 13 | 155 |

All positions 0–10 have zero unknowns. The 183 exact inputs are preserved in `FRONTIER14_UNKNOWN.txt`.

## Method and limits

The campaign used the current unified compositional certificate, `classify_origins_with` with 40 development rounds and a 12,000-node DAG cap, then attempted head-first reachable-state search on each unknown at node caps 8, 32 and 128 (leaf cap 512). The exhaustive tree count and origin accounting identity passed. The run was CI job 141162969708 in workflow run 46204186856, on branch `research/frontier14` commit `6aba122db277f4ee236314de8b48e1f2146ee6d8`; runtime 22.56 seconds. This is exhaustive finite enumeration at fourteen leaves, with incomplete classification. `Unknown` means the chosen finite budgets and recognizer did not decide that marking; it is not evidence of permanent protection or of exposure.

## Next mathematical target

The residuals concentrate at the last three preorder leaves (2, 26, 155). Analyze their common structural suffix and test stronger observation languages before increasing the global search budget. In particular compare the T14-extended certificate and the seven D-family grammars, then derive a shared grammar for the new terminal-leaf residuals if the structure supports it. Do not claim all fourteen-leaf markings classified until every one is either given an explicit exposure witness or a kernel-checked protection certificate. No general regularity, decidability, universality, novelty, or prize claim.

## Residual structure

Parsing all 183 stored trees gives the following exact shape summaries:

- Root split (left leaves + right leaves): `1+13: 14`, `4+10: 63`, `5+9: 55`, `6+8: 17`, `12+2: 9`, `13+1: 25`.
- Root left-spine arity: `1: 14`, `3: 97`, `4: 67`, `5: 5`.
- Marked-leaf depth: `2: 10`, `3: 114`, `4: 35`, `5: 19`, `6: 5`.
- Root-to-mark path counts: `RR: 9`, `RRR: 114`, `RRRR: 26`, `RRRRR: 5`, `RRRRRR: 1`, `LR: 1`, `LRRR: 9`, `LRRRR: 13`, `LRRRRR: 2`, `LLRRRR: 1`, `RLRRR: 1`, `RLRRRR: 1`.

Thus every residual mark is in preorder position 11, 12, or 13, and the overwhelming majority lie on the final right spine. This is a useful structural clue, not yet a grammar or proof.


## T14-extended certificate follow-up

The separate extended-certificate campaign completed successfully in CI run
46204439397, job 141163744238, at commit
`ac25db05389e21692330f146300ed8d365e17dd0` (234.79 seconds).

Using the T14-extended compositional certificate and head-first budgets
128, 512, 2,048 and 8,192 nodes (leaf cap 1,024) gives:

- Exposed: 6,317,434 (unchanged).
- Certified: 372,775, an increase of only two.
- Pre-search unknown: 181.
- Rescued by head-first reachability: zero.
- Remaining unknown: 181, at positions 11: 2, 12: 26, 13: 153.

The stronger certificate therefore adds only two proofs, and increasing the
head-first budget does not resolve the other 181. These remain unknown, not
evidence of either permanent protection or exposure.

The next isolated CI campaign at commit
`7d5f885e6ce0dc6c12f0c14f2c6e8319f0975f43` tests an 80-round/48,000-node
shared-development retry and all seven audited D-family languages plus the
T14 grammar. Its result is recorded below.

## Audited D-family follow-up — completed

CI run [46204737613](https://github.com/sguzman/lemora/actions/runs/46204737613), job 141164688502, tested commit `7d5f885e6ce0dc6c12f0c14f2c6e8319f0975f43`. Exactly one opt-in test passed in 426.24 seconds; routine Lean and verifier jobs were intentionally skipped. Results: 183 initial unknowns, 2 T14-extended hits, 2 deeper-development certificate hits, then 82 additional first-hit matches to audited observation certificates. No new exposure witnesses. First-hit counts: T14=0, D1=14, D2=7, D3=7, D4=14, D5=7, D8=16, D10=17. Final unresolved count: 97. Accounting: 6,317,434 exposed + 372,859 computationally certified + 97 unknown = 6,690,390 markings. The new fourteen-leaf instances have not been individually checked by Lean. The log printed only the first 32 of 97; the original 183 exact inputs remain available.

## W2-CM — compositional certificate lifts and full residual export

Commit `4ba67e959ec5e8ce6e87739efe0c4001b3fbd323` extends the isolated campaign with complete baseline/final residual logging, root-to-mark path and sibling-leaf-count profiles, and separate compositional closures of the eight existing T14/D-family observation languages (construction cap 300, quotient and exact observation audit before use). Test direct membership first, then sound head-first reachability (256 nodes, 1024 leaves) for the 97 residuals. Separate lifts intentionally avoid a potentially explosive joint product. Structural signatures are diagnostics, not proofs of equivalent behavior. Require the prior count of 97 and accounting of every newly classified marking. No new classification claim until actual CI results are inspected. A failed construction or capped reachability is not a negative result. If a lifted language fails the audit, the test fails and its result must not be used. Next: collect all exact residuals from the completed log and use the profiles to construct a common suffix grammar or a justified combination of certificate languages.

## W2-CM — completed: 13 additional certificates

[Run 46209731269](https://github.com/sguzman/lemora/actions/runs/46209731269), job 141180507137, exact source commit 4ba67e959ec5e8ce6e87739efe0c4001b3fbd323, passed one test (356.55 s). All eight compositional quotients passed exact observation audits; state counts T14=13, D1=40, D2=40, D3=49, D4=36, D5=38, D8=40, D10=38. First-hit classifications: D1 reachable 2, D2 direct 1, D3 direct 1, D4 direct 1 and reachable 1, D5 direct 1, D8 reachable 2, D10 reachable 4. Four direct and nine reachable, total 13; residual 84. Totals: 6,317,434 exposed + 372,872 computationally certified + 84 unknown = 6,690,390. Individual new instances are not Lean-checked. Full 84 exact marked trees (one H, thirteen S) extracted from final-residual log, validated unique and 14 leaves, committed as `FRONTIER14_RESIDUAL84.txt` at 26182e91985a61a76ef71faa79c64d20812bb879. Origin distribution 11:2, 12:14, 13:68. Dominant profile R4/R8/R1 contains 49 cases, all exactly L0 ((S P)(S H)) with L0=(S(SS))S and seven-leaf pure P. Other profile counts: L1/R4/R7/R1=9; R5/R7/R1=6; R6/R1/R1/R4/R1=5; R12/R1=5; L1/R4/R1/R6/R1=3; remaining profiles are seven singleton signatures (R4/R6/R2/R1; R4/L1/R1/R6/R1; R5/R1/R1/R1/R4/R1; R6/R6/R1; L2/R3/R1/R6/R1; L1/L1/R3/R1/R6/R1; L1/R12). These counts sum to 84.

## W2-CN — targeted recurrence grammar synthesis

Source commit be6b143663f329a19ae09782c6dc4049c6bf8cbf replaces the opt-in CI entrypoint with a targeted replay of the persisted 84 templates; full previous sweep remains reproducible as `fourteen_leaf_full_frontier_replay`. For each of the 49 dominant cases, generalize the W2-BS grammar by retaining G/J/K productions, using the actual fixed P in D=S P(S H), and adding each pre-exit phase of P Z followed by K as an independent-occurrence grammar production. Stop on opaque Z head, or skip if trace/grammar caps are reached. Materialize bottom-up bitsets, minimize and independently audit exact head/argument closure and bad accepting heads. Reject failed candidates; only audited languages may certify any of the 84 by direct membership or bounded sound head-reachability into that term's own grammar. This is a heuristic generator, not a theorem that arbitrary P is safe. New CI results pending. Next: inspect audits, preserve exact hits/residuals, compare rejected macro exit forms, and formalize successful instances with concrete Lean certificates.

## W2-CN — completed: 19 further direct certificates

[CI 46210722433](https://github.com/sguzman/lemora/actions/runs/46210722433), job 141183596315, exact source be6b143663f329a19ae09782c6dc4049c6bf8cbf passed one test (0.06 s). 49 candidates: 19 audited, 24 rejected, 6 construction skipped. All 19 hits direct, residual 65. Totals 6,317,434 exposed + 372,891 computationally certified + 65 unknown = 6,690,390. Each of the 24 rejected candidates had exactly one head crossing, 1–13 argument crossings and no bad accepting head; this indicates failure of the candidate invariant, not exposure. Six skipped are inconclusive. Exact residuals in FRONTIER14_RESIDUAL65.txt (6f337f04aee68c7d25256ff2bbf374bc17c76150); exact certificate assignments in FRONTIER14_MACRO19.txt (7acf543127b8bbc6d1d862ee1bdd08ff27696518). Individual Lean proofs remain pending.

## W2-CO — arbitrary pure-prefix recurrence

Remaining 30 original-family macro cases include opaque exits with pure prefix applications Q Z not generated by the previous finite list. Hypothesis: add G ::= Pure G to the fixed-D recurrence grammar. Pure Q remains pure under head contraction. For head-normal Q=S a b the contraction Q g -> (a g)(b g) is in G by Pure G and G G; Q=S or S a give one- or two-argument S-headed terms, so their additional G arguments also admit the expected contractions. This observation motivates the candidate but does not by itself prove closure of the full phase and frozen-suffix grammar. For each of 30 remaining dominant cases, generate the widened grammar, minimize and require exact head/argument/bad-head observation audit. Test direct membership of all 65 residuals only. Source f77b07094d937bdf4fd94518d2ab1f6c063b9d38 also replays all 19 previous direct proofs and exports full deterministic tables for subsequent Lean kernel replay. Preserve earlier targeted replay as fourteen_leaf_macro19_replay. No widened-language result until CI inspected; no general universality result.

## W2-CO — completed: generic pure prefixes repair all 24 rejected grammars

[CI 46211183936](https://github.com/sguzman/lemora/actions/runs/46211183936), job 141185023829, exact source f77b07094d937bdf4fd94518d2ab1f6c063b9d38, passed one test (0.15 s). Of the 30 targeted cases, 24 audited, 0 rejected, 6 skipped. Each of the 24 has direct membership; the widened grammar repairs every previously rejected candidate. No assertion about the skipped cases. Updated count: 6,317,434 exposed + 372,915 computationally certified + 41 unknown = 6,690,390. Exact 41 residuals in FRONTIER14_RESIDUAL41.txt (635e670e28cefab16c1d1c8142b3029f065d872d). All 43 direct machines from W2-CN/CO exported in FRONTIER14_KERNEL43.json (c6c708b2a11589d3c61edcb52cce011a53e674cc), including exact input, transition table, initial states and accepting set.

## W2-CP — parallel kernel replay and wider recurrence contexts

Kernel branch research/frontier14-kernel43 based on main, source commit 3cc071da25a59fdbff305c52bc45f9a5ece65334. Independently recomputed exact head/argument/bad-head closure over every finite state and checked each of the 43 direct inputs against its machine; 22–34 states. Generated 43 ObservationCertificate definitions and permanent-protection theorems using kernel `by decide` and 86 explicit axiom print commands in Foundation.lean. [Lean CI 46212089725](https://github.com/sguzman/lemora/actions/runs/46212089725) pending; do not claim formal verification before checking all expected declarations and forbidden-axiom audit. This separate branch avoids blocking the computational frontier. The original 13 compositional-lift and 86 earlier additional classifications still need exact instance formalization if desired.

Computational source 706a04c89de2fd336778e7cc919c7c945e809adb: search all 41 residuals for D=S P(S H) subtrees; generalize only active J and Phase by appending Pure suffixes, not arbitrary G. Extend opaque macro trace budget (64 steps, 2048 leaves) and grammar pattern bitset capacity (512 flags), materialization cap 500; include formerly skipped two-argument S terminal phase with K and let exact observation audit reject unsound candidates. For the 41 inputs, try direct membership and own-macro head-reachable entry, then bounded contextual exposure BFS (4096 states, depth 8, leaf cap 512); negative budget results remain unknown. Export direct machines. [CI 46212157273](https://github.com/sguzman/lemora/actions/runs/46212157273) pending. The historical run is reproducible at its exact source commit; named replay functions share the widened bitset implementation. Next review both CI results, preserve hits and remaining inputs, verify all kernel audit lines and integrate branch only after successful proof checks.

## W2-CP — completed: active suffix extensions

[CI 46212157273](https://github.com/sguzman/lemora/actions/runs/46212157273), job 141188058207, exact source 706a04c89de2fd336778e7cc919c7c945e809adb passed one test (1.06 s). 21 macro candidates, 14 audited, 6 rejected (one head crossing, no argument or bad-head crossings), one skipped. 15 hits: five direct, ten reachable; zero exposure witnesses; residual 26. Four of the six prior skipped seven-leaf macros now certify directly; nine trailing-S cases and one double-trailing-S case entered an audited language. Exact residuals and hits: FRONTIER14_RESIDUAL26.txt (13c29c91df38390aaf32d092221c8a13bd689dd6), FRONTIER14_SUFFIX15.txt (aa6ccccfaa2ee851c883604f04c5f69659f6ba2f), five directly exported machines FRONTIER14_KERNEL5.json (89d7652a51eec6436ac6dd71b81c80c74210bbec). Independent JavaScript reconstruction of the same recurrence grammar, finite reachable mask saturation and quotient, exhaustive observation-relation audit, and contextual BFS recovered all 15 explicit entry witnesses, depths 0 for five direct, 4 for nine, 3 for one; saved in FRONTIER14_SUFFIX_WITNESSES.json (80ee92eccc72597e18e9da93939a9f637d972e1c). Generated 15 proof drafts in Frontier14SuffixDraft.lean.txt (9df7ae360118c0a8208ea839696df66e0867c8fa), with exact concrete reduction paths and kernel `by decide` obligations. Drafts are not yet Lean-checked; integrate after the pending 43-proof branch passes.

## W2-CQ — completed: tower and shield extension

For the T14 R/A/E grammar extend the payload language B ::= H | S H and E ::= A B | E E | E Pure. Every A is S-headed of arity at least two; every E is S-headed of arity at least three and can retain a pure suffix while the left E evolves. The old R/A proof gives closure of A under head reduction; when A=S a b has no head step, A B contracts to (a B)(b B), in E E. All B terms are observation safe. Thus the widened E grammar is observation-closed by structural induction. For a different recurrence input, replace fixed shield S H by (S S)(S H), and add the safe K alternatives ((S S)(S H))G and (S G)((S H)G), linked by head contraction. Exact finite observation audit verifies the whole grammar, including overlaps. [CI 46212405706](https://github.com/sguzman/lemora/actions/runs/46212405706), job 141188814032 at 0a2cd10f44b0d85fc7b895755a6d2cae6e5a57fc passed (6.14 s). Tower 12 states, 6 head and 47 argument pairs, zero crossings/bad; wider shield 22 states, 21 head and 160 argument pairs, zero violations. One direct wide-shield hit, one reachable tower suffix hit. 26 -> 24 unknown; 6,317,434 exposed + 372,932 computationally certified + 24 unknown = 6,690,390. Exact residual and hit datasets FRONTIER14_RESIDUAL24.txt (2b0d92ff589439b0e9907374559a8e578592c069), FRONTIER14_TOWER2.txt (4a989d69b58086d5890dfc89175818c021355ef7). No new kernel-checked instance claims yet.

## W2-CR — compositional closure of synthesized recurrence languages

Source 82bd018649dc1e33a5d99c463a510c2d24f28842 regenerates original, generic-prefix and suffix candidates for macros found in the 84-case baseline, plus the new tower and shield languages, independently auditing every seed and each materialized compositional closure (cap 500). Exact duplicate quotiented tables omitted; direct membership then bounded head-state entry (256 nodes, 1024 leaves) for all 24 residuals, related macro certificates prioritized. Short explicit contextual BFS witness attempted for every hit, with machine table export if found. Any residual remains inconclusive. CI pending. Preserve exact result before proceeding; 43-proof branch run 46212089725 remains pending (verifier passed, Lean executing).

## W2-CR — completed: no additional classifications

[CI 46212608913](https://github.com/sguzman/lemora/actions/runs/46212608913), job 141189456875, exact source 82bd018649dc1e33a5d99c463a510c2d24f28842, passed one test (64.27 s). 144 audited seeds, 144 distinct quotiented compositional closures, zero construction caps, zero direct or reachable hits at the tested bounds. All 24 remain unresolved. This is not evidence of unprotectability and should not be repeated unchanged.

## W2-CS — bounded pure reduction and greatest safe abstract kernel

The 24 exact templates reduce by concrete contractions entirely within pure subterms to 16 distinct marked descendants (not necessarily normal forms). Five individual reduction runs reached the leaf/step cap; the other 19 reached a term with no redex inside any pure subterm. Equality of descendants, even capped ones, suffices for grouping by confluence and persistent unsafety. Nontrivial groups using one-based line numbers of FRONTIER14_RESIDUAL24.txt: {4,8}, {5,6,9,10}, {12,14}, {13,15}, {20,21}, {23,24}. Remaining ten groups are singletons. Explicit finite paths, endpoints and cap status in FRONTIER14_RESIDUAL24_PURE_NORMAL.json, commit 075c4645cedeea110acbf8828a032cd044bc519b. The file's field `normal` means the endpoint of the recorded bounded procedure, not a normality theorem for capped cases. This grouping reduces the independent protection/exposure obligations to at most 16, but changes none of the counts until a representative is classified.

New algorithm: for any fixed finite bottom-up algebra, construct the exact abstract head and spine-argument relations and bad-head state set B. Let U be reverse reachability of B along the union of the relations. Its complement among realized states is the greatest observation-closed safe accepting set: an accepting set must avoid B and be closed under both edges, hence cannot contain any state with a finite path to B; conversely the complement of U is closed and disjoint from B. This gives a sound certificate even for a partition obtained from a rejected candidate grammar, without assuming the originally guessed accepting set. Nonmembership is only abstraction-relative, because abstract edges can concatenate incompatible representatives. Product refinement can distinguish these representatives. Source dc2520b3231cd2bfb9ab66f19d693e366fb098be refactors exact relations, computes the kernel, checks audit before and after quotient, checks that previously valid realized accepting states survive, and tries same-macro and tower product partitions (180-state product cap) with direct and bounded head-state entry on all 24 residuals. No new classification until CI verified. 

### W2-CS verified outcome

[CI 46213000586](https://github.com/sguzman/lemora/actions/runs/46213000586), job 141190672614, exact source dc2520b3231cd2bfb9ab66f19d693e366fb098be, passed one opt-in test (7.01 s). Eleven raw partitions, thirteen product refinements, zero caps, 21 distinct minimized kernels. Exact audits of each safety kernel and its quotient passed. No direct or bounded reachable hits: all 24 remain unknown. The greatest-kernel construction is valid independently of these negative classification results, but the partitions are too coarse for the remaining cases. No global completeness claim. Do not rerun unchanged.

### W2-CT — split formal verification and next recurrence targets

Started independent kernel branch research/frontier14-kernel15 from main, commit a1aafc1896e9e7f2235725e0d741c3d15e8873e3: inserted 15 existing suffix proof drafts into Foundation.lean, with exact finite entry paths, 15 certificates, 15 protection theorems and 45 axiom print commands. [CI 46213061748](https://github.com/sguzman/lemora/actions/runs/46213061748) pending; first 43-proof branch CI 46212089725 still checking Lean, Rust verifier passed. Keep branches separate until audit, then reconcile nonoverlapping definitions; no new formal verification claim.

For the next mathematical iteration, prioritize pure-prefix representatives 17–21, rather than retesting existing D-family partitions. Four inputs have form L0 Q (S H), where L0=(S(SS))S and Q is pure, and the fifth reaches the fourth by one root/head step. In three head contractions L0 Q (S H) reaches Q (S H) W, W=(Q(S Q))(S H). The next head phase duplicates W as a trailing argument of the pure prefix and of (S H)W. Explicit traces show convergence of the pure-prefix phase for 18/19/20 after 4/5/6 more steps (modulo their respective W suffixes); this is a pattern to investigate, not a permanent-protection proof. The bounded pure-normalization grouping also identifies {4,8}, {5,6,9,10}, {12,14}, {13,15}, {20,21}, {23,24}. Aim to prove an unbounded recurrent grammar with explicit safe payload classes instead of unrestricted G/K mixing, which can apply a marked hole. Record every new candidate's exact observation audit.

## W2-CU — pure-prefix recurrent core (independent audit succeeded)

For cases 17–20 the pure prefix Q head-reduces in 4,5,6,7 steps, respectively, to S(B T)(T(B T)), B=S S. Case 17 has T=(S(S(SS)))(SS); cases 18–20 share T=((SS)(S(SS)))(SS). Consequently, with R=(T(B T))Z, the normalized Q Z reduces as Q Z -> (B T Z)R -> (S Z)(T Z)R -> Z R ((T Z)R). Its opaque Z head receives two G arguments whenever Z is G, since R and T Z are Pure G and (T Z)R is G G. The original Q first executes its pure head prefix. Define fixed seed Q and all its pure head phases in G, with G ::= Q-phase | Pure G | G G | J; J ::= Q G | (G G) G | J O | opaque Q G pre-exit phases; O ::= Pure | H | S H | G | J | (S H)G. Here Q-phase includes original Q and its terminal S-headed form; Q G phases are generated both from original Q and terminal Q. The independent occurrences of G in phases form a regular overapproximation. Unlike prior D macro, the Q seed is pure and the active J can retain any O suffix; K remains a frozen safe observation, not a general G. In three head steps L0 Q (S H) reaches S Q (S H) W with W=(Q(S Q))(S H), and one more gives (Q W)((S H)W); W belongs to J by Q G and J O, Q W belongs to J, and (S H)W belongs to O. Case 21 reaches case 20 in one step. (This corrects the prior informal three-step display: the S head in S Q (S H) W is essential.) The finite observation audit, not the macro pattern alone, establishes soundness.

Independent JavaScript bottom-up bitmask saturation and exact closure audits yielded raw-state counts 65,71,76,81, each with zero head/argument crossings and zero accepting bad-head states. Concrete head entry of cases 17–20 at depth four and case 21 at depth five, with no other hit through depth 12. This is independent computational evidence for five additional protections (prospective residual 19); retain official count 24 until the Rust replay is verified. Source d56487b18b776e8fd4d50f2a4d6f7f116971a853 constructs the four grammars, checks exact closure before/after quotient, requires all five hits and exports machine tables and concrete entry paths. No general universality claim and no individual Lean verification of these five yet.

### W2-CU generalized analytical recurrence lemma

**Claim (analytical proof, not yet Lean formalized).** Let Q,T,V be pure S terms and suppose Q has a finite head-only reduction to S ((S S) T) V, with the last expression head-normal (arity two). Write L0=S(S S)S, B=S S, and H for an inert marked leaf. Then L0 Q (S H) is permanently protected. This permits arbitrary pure T,V, not only the two observed fourteen-leaf instances. More generally the active language below is observation-closed together with O.

Proof: let Q_i be all the pure terms on the chosen finite head prefix, including Q and terminal Q_* = S(B T)V. Define mutually inductive tree languages G,J,O. G ::= Q_i | Pure G | G G | J. O ::= Pure | H | S H | G | J | (S H)G. J ::= Q_i G | ((B T)G)(V G) | (S G)(T G)(V G) | (G G)G | J O. All occurrences of nonterminals in these productions are independent, and Pure means all pure S terms. The displayed intermediate phase ((B T)G)(V G) has S head of arity at least three; (S G)(T G)(V G) has arity three. Every Q_i has arity at least two, since each nonterminal phase has a head redex and Q_* has arity two. Every G is S-headed with at least one argument, and every J has at least three arguments, by simultaneous structural induction. Moreover, any head-normal G of arity one is S g with g in G; any head-normal G of arity two is S a b with a,b each Pure or G. Indeed the Q_i case is pure and head-normal only at Q_*; Pure G with no head step has pure prefix of arity zero or one; G G with no head step has left G of arity one; J cannot be head-normal.

Prove head closure of G and J simultaneously by induction on grammar derivations. Q_i steps stay in the finite prefix. Pure G: a head step of the pure left prefix remains pure; if the pure prefix is head-normal with two arguments, contraction produces (a g)(b g) with a,b pure, hence G G; smaller arities give no step. G G: a head step in its left G stays G by induction; a head-normal left G of arity two contracts to (a g)(b g), with both in G (using either Pure G or G G); an arity-one left G gives no head step. J as a G production uses J closure. For J=Q_i G, before the last pure phase the next Q_i gives J; at the terminal Q_* the successive actual head contractions enter the two displayed J phases, then (g r)((T g)r), where r=V g. This belongs to (G G)G. Independent G occurrences in the two displayed phases do not invalidate closure: the duplicated argument r is a G term and the exit still belongs to (G G)G. For J=(g x)y, if g has a head step, the resulting prefix remains in G by induction. Otherwise if g=S a has arity one, contraction yields (a y)(x y), in (G G)G since a in G; if g=S a b has arity two, contraction yields ((a x)(b x))y, again in (G G)G. For J O, the head step occurs in the already-active J, so closure follows by induction.

Every spine argument of G and J belongs to O: pure prefix arguments and Q_i arguments are Pure, trailing G and O operands belong to O, and the intermediate J phases contribute only pure and G terms. This follows structurally through left applications; the extra O production (S H)G has spine arguments H and G and no head step. S H similarly has sole argument H; pure terms have only pure observations; H alone has no applied-hole head. Therefore O is observation-closed and excludes applied-hole heads. By the established observation characterization, every O term is permanently protected. In particular S Q is G (Pure G), Q(S Q) is J, and W=Q(S Q)(S H) is J by J O. Then Q W is J, (S H)W is O, and (Q W)((S H)W) is J. The four explicit head steps from L0 Q(S H) enter that term. Backward preservation via confluence and persistent unsafety proves the claim. No bounded growth assumption is used. This proof is independent of the finite automaton search, but needs Lean formalization and external novelty review; it is not a general universality result.

### W2-CU verified finite-instance outcome

[CI 46213441237](https://github.com/sguzman/lemora/actions/runs/46213441237), job 141192041396, exact source d56487b18b776e8fd4d50f2a4d6f7f116971a853 passed one test (0.02 s). Four independently audited raw grammars with state counts 65,71,76,81 and head/argument relation counts (109,1735),(125,1954),(130,2154),(132,2356); no violations. Quotients audited as well; five exact entry witnesses with minimized states 26,28,29,31,31 and depths 4,4,4,4,5. 24 -> 19 unknown; totals 6,317,434 exposed, 372,937 computationally certified, 19 unresolved (6,690,390 total). Exact residual list FRONTIER14_RESIDUAL19.txt commit 24b8dbe3ee80a1fce286a4d6b974956f78aee9eb, five machines and witnesses FRONTIER14_PURE_PREFIX5.json commit 684775e8a73acacf9fc59c5f8eba76db6bb22d45. Independently rechecked full finite relation closure and replayed all five explicit concrete entry paths, then generated Frontier14PrefixDraft.lean.txt (7d6c923ae796171d1831bd7863fc4708955c2031) with five certificates, finite reduction entry proofs and 15 axiom print commands. Kernel checks pending. Next focus on the D family whose opaque exits consume K, and the nested-shield S(S D) variants. Do not repeat existing closure tests unchanged; distinguish capped runs and unverified drafts.

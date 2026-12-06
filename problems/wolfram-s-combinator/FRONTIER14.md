# W2-CL — Fourteen-leaf frontier

## W2-DW — shared-117 retry results (2026-11-30)

The targeted matrix retry 46272274270 attempt 2 ended without additional
audited proofs. For batches 1, 3, 4, 5, 6, and 7, captured job logs explicitly
report GitHub runner shutdown with exit code 143, not Lean proof errors.
Batches 2, 8, and 9 ended cancelled without usable verifier output. Successful
batches 10–12 and their 84 audited theorems are preserved. No new theorem is
counted; the individual protection count remains 117/183.

To avoid retrying the full failed matrix at once, batch 1 was rerun alone:
workflow run 46272274270, job 142192474444, source commit
`da64198b1017c7a57459288d7dabb8ff0855f7d3`. It has completed dependency setup
and its exact-batch Lean verifier is in progress. Its result and exact axiom
output must be audited before counting anything. If it succeeds, retry
the remaining failed batches individually. This recovery work concerns only
the fourteen-leaf finite classification and is not a proof of the general
conjecture.

Checkpoint poll at 2026-11-30 21:44 UTC confirms job 142192474444 is still
`in_progress` in the exact verifier step; its live logs are unavailable until
completion. No Lean output is available, so this poll adds no theorem and the
count remains 117/183. Continue polling this same job before deciding whether
to audit a success or record a runner interruption.

## Current kernel checkpoint, 2026-11-30

Final-only CI run 46497874151 at source commit
`3044b3d3adea0a7976e86544c49bc14bcbe79980` passed both `case74_protected` and
`case75_protected` in Lean and printed their axiom dependencies:
`[propext, Classical.choice, Quot.sound]` for each. The compile wrapper found
no forbidden `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` dependency.
The run imported the pinned verified machine artifacts and all 129 check
modules for the 512 row/label blocks. Both generated sources, `.olean` files,
and logs are in CI artifact `compact-large-protection-proofs`.

The count is now 117/183 individually kernel-verified residuals; 66 explicit
proofs remain. All 183 have computational witnesses. This establishes these
two concrete fourteen-leaf protection instances only; no general universality
or full-conjecture result follows.

## Explicit backlog status

Shared-117 CI run 46272274270 at source `da64198b1017c7a57459288d7dabb8ff0855f7d3`
completed batches 10–12, covering 84 Lean-verified protection theorems; their
artifacts remain available and the checked archive records all 84. The other
nine jobs ended on runner-shutdown signals, not Lean errors. A targeted rerun
of batches 1–9 is now active. Its outcomes remain pending and do not change the
117/183 proof count until exact theorem axioms are audited.

## Compressed-witness kernel replay, cases 74 and 75

CI run 46475772570 compiled both case data modules and all six check shards.
The shard logs contain 129 modules covering 512 bounded row/label blocks,
with zero forbidden-axiom hits. These are intermediate table checks, not the
aggregate reflected-protection theorems. The final aggregation job stopped
before Lean elaboration because its generated proof module was not staged at
the compiler wrapper's expected source path. The script is fixed and a
final-only workflow reuses the successful artifacts. Until that run's exact
`case74_protected` and `case75_protected` declarations and axiom logs pass, the
verified residual count remains 115/183 and neither compressed witness is
claimed as Lean-proved. Final-only run 46491929431 imported all artifacts but
hit Lean's recursion-depth limit while elaborating the finite-index aggregate
row/label lemmas, before reaching `case74_protected`. The assembler now gives
those aggregate lemmas the same high recursion-depth and unlimited-heartbeat
options used by the individual checks, but this did not resolve the failure.
Line mapping showed recursion errors at the earlier graph-node denotation
lemmas. Run 46493627382 also confirmed the first chunk assembler placed its
aggregate declarations after the protection theorem. The assembler now scopes
the options around node lemmas, emits at-most-16-block aggregate chunks before
the protection theorem, and prints aggregate axiom lists. Run 46494522246
elaborated the node and aggregate lemmas, but failed in case74's
`reflected_protection` application; case75 was skipped. The script now gives
row and label soundness proofs explicit local names before that application.
Run 46496347580 still hit recursion depth; its generated Lean artifact showed
the draft's high-depth options had been lost while filtering the aggregate
proofs. The assembler now explicitly emits those options around the final
theorem. Neither theorem is yet claimed; rerun evidence is pending.
Run 46497336459 compiled both protection theorem declarations, but the
generated module omitted their `#print axioms` commands. Compilation alone
does not meet the required axiom-audit gate, so the residual count remains
115/183. The filter now preserves the final theorem axiom prints while still
removing per-block declarations; rerun to obtain that evidence.

# W2-DU — resumed compressed-witness kernel replay (2026-11-30)

The owner resumed the campaign after the migration pause. The remaining
recorded task is case74 and case75, not a larger leaf frontier. Their source
graph, proof rows and reflected-protection drafts are preserved in
`compact-witnesses/`. The exact case74 graph/row blobs match the successful
large-data pilot at `research/frontier14-compact` commit
`243706395d33b487b36a5a05b9437458eb5d1d3c`; the required imported compact
certificate artifacts from run 46283958333 were checked and remain available.

An isolated branch based on the paused checkpoint stages reproducible
128-entry kernel checks: 124 row and 160 label blocks for case74, 99 row and
129 label blocks for case75. Six CI shards compile the blocks, followed by
aggregate reflected-protection proofs for both exact inputs. The manifest pins
source blobs and block accounting. This is staged work only; no CI result or
additional kernel-verified residual is claimed until the final proof modules
and their axiom logs pass. At resume, 115/183 residuals were kernel verified,
with 66 explicit and two compressed residuals pending.

Next: inspect the pushed workflow's data compilation, every block shard, and
both aggregate theorem audits. If successful, update the verified count and
resume the existing explicit backlog. If a block or final theorem fails,
retain exact logs, repair only the identified issue, and rerun that bounded
scope. Do not expand the frontier or infer exposure/protection from a partial
module result.

First resumed workflow run 46473991865 compiled both case data modules, then
all six check shards exited before Lean elaboration because generated source
was not copied to the established compiler wrapper's expected source path.
This is a script-path failure, not a check result. The wrapper is corrected;
rerun and require every block and both aggregate theorem audits before changing
the 115/183 verified count.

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

## W2-CV — frozen-suffix distinctions and parallel kernel recovery

The original 43-proof Lean job 141187839908 in run 46212089725 failed after a runner shutdown at 02:01:50 UTC; logs report shutdown signal and cancellation, not a mathematical proof error, and no new f14Direct axiom output was obtained. Its Rust verifier passed. The 15-proof run 46213061748 remained in progress when checked. To avoid repeated historical concrete-table checks and oversized proof jobs, branch research/frontier14-kernel-batches (main-derived) contains the verbatim general declaration core extracted from main Foundation.lean (source blob identified in Core.lean.txt), and all 63 new candidate certificates/proofs grouped by five declarations per batch (last group three). Core commit d745bbb0943b2e3141eac7a7e74cc6fc63affe5f, proof payload 2b0ee2e2c583c468e99b764e0ee15bae3b15055b, matrix workflow 6489f3b80af33eba988dd21340622d78145f78c6. [CI 46214233607](https://github.com/sguzman/lemora/actions/runs/46214233607) queued on inspection; max parallel five, 13 independent batches, each checks exact expected declarations and all printed axiom names, rejects forbidden axioms. Main unchanged. This core extraction and batch workflow are unverified until CI results; the prior failure was an infrastructure interruption, not evidence that the declarations are correct or incorrect.

Remaining recurrence macro exit hypothesis: a frozen K=(S H)G is safe in isolation but K R is unsafe, so adding K to the recursive G language is invalid. The new raw partitions retain every finite opaque P G K head phase, including after the K-consuming step, and the individual spine argument patterns as bottom-up state flags. The guessed accepting set is discarded in favor of the exact greatest observation-safe kernel. Also test product refinement with an independent finite partition of pure versus marked terms, head identity, capped arity, and first two spine-argument categories (pure, H, S H, applied shield, other). Add head-normal pure P alternatives (bounded finite procedure). All candidates must pass exact observation audit before testing direct or bounded reachable entry. Source c4272f5607333c9f103cd661aa397e20185a082c; [CI 46214426510](https://github.com/sguzman/lemora/actions/runs/46214426510) queued at inspection. No additional classification from this unverified run.

Independent hash-consed exact observation graph diagnostic (no unfolded leaf-size cap): intern S, H and application child-ID pairs; record head contraction by rebuilding only the outer spine with shared arguments; enqueue every spine argument and head successor; prune pure subterms, inert H, and accepting evaluations under 61 distinct exact audited automata deduplicated from the 63 exported instance machines. Soundness of a complete pruned graph follows from the observation characterization; an applied-H observation is an exposure witness; any cap leaves unknown. Bounds 12,000 processed observation nodes, 70,000 interned DAG nodes, spine arity 1,500. All 19 remain unknown; 17 reached the observation-node cap, cases 3 and 17 reached the DAG cap at 820/823 processed observations with maximum seen spine arity 329. Others reached maximum arity 20–49. No exposure witness or complete finite graph. Exact diagnostic output FRONTIER14_DAG_DIAGNOSTIC.json commit 8044f65326786272f225f6f0a0f8f1e0343e374f. This is an independent bounded JS diagnostic, not a Rust replay or a proof. The two DAG-limited cases share one long-spine pattern, motivating a suffix-list recurrence distinct from ordinary frozen-K cases. Avoid repeating unchanged bounded scans. Next inspect both CI runs; if frozen-exit refinements yield no hits, prioritize a phase grammar with genuinely distinct safe payload classes and a suffix-list invariant for those two cases. No new kernel or classification claims. Current accounting 6,317,434 exposed + 372,937 computationally certified + 19 unknown = 6,690,390.

## W2-CW — pure second operands and exact contextual entries

Both monolithic Lean jobs 46212089725 and 46213061748 were interrupted by runner shutdown signals (the latter at 02:09:20 UTC, exit 143), after Rust verifiers succeeded. Neither produced any new f14 instance axiom lines; no kernel verification claim. The replacement 13-batch workflow 46214233607 and frozen-exit test 46214426510 remained queued throughout this iteration. No further speculative CI retries were launched for those jobs.

Independent JavaScript experiment: tested 77 grammar variants (seven fixed P, eleven production combinations) with reachable bottom-up mask saturation, exact head/argument closure and bad-head audits. The decisive additional recursive production is G ::= (S G) Pure, not G Pure. A term S g p of this form, when applied to g', contracts to (g g')(p g'), both in G via G G and Pure G. For the two long opaque P G K exits, also include the full two-argument pre-exit phases, not merely the phases of P G with K appended. The entire combined grammar must still pass exact audit; the local identity alone is insufficient. For P=((S((SS)S))S), the new pure-operand production suffices without full-exit phases. Three audited machines: raw 82/121/37 states, quotient 44/35/19, exact head/argument pairs 86/854,55/473,20/133 respectively; one bad state each, none accepting, zero crossings. Original RESIDUAL19 line IDs 1,2,3,16,17 enter at head depths 0,0,0,2,1. In particular both previously DAG-limited long-spine cases 3/17 are covered. Exact machine tables and paths FRONTIER14_PURE_OPERAND5.json commit 001a97f2a94a0c265f09d2da7fa0aa828e4a4b4c.

Bounded contextual BFS against these three audited machines (depth 12, unfolded leaf cap 512, max 15k queued terms, 100k interned DAG nodes) on the 14 remaining inputs finds two more entries (original RESIDUAL19 line IDs 18,19), both into nested-shield, paths [[L],[],[R]] and [[L,L],[L],[],[R]], respectively. All other 12 remain unknown; absence of a bounded witness is not a proof. Exact paths independently replayed and membership checked again. Combined seven machine-and-witness records in FRONTIER14_PURE_OPERAND7.json (1157e4753d1e4cfa951a8f2be520705cead7943a), exact remaining candidate list FRONTIER14_RESIDUAL12_CANDIDATE.txt (ee9951c6ea61d715360cb4c2772a294bce0f6d2c). Independent computational evidence supports 19 -> 12, but keep Rust-replayed official count at 19 until CI. Rust source e5b8021f076630fad98e83daa3974074c3a485bd reproduces the three grammars and five head-entry hits; source 6fa2bd8ffc3f7fd6a45d4d6e2823e64339bef6ba adds the two explicit contextual paths and requires all seven hits. No new individual Lean proof checked. Next: inspect queued runs, persist Rust-replayed outcome, formalize exact seven witnesses, analyze remaining shorter D macro exits (P=((SS)S), P=((SS)S)(S(SS)), and P=((S(SS))S)(SS) / its head equivalent); avoid unsafe unrestricted G K or G Pure rules. No general universality claim.

## W2-CX/CY — complete candidate classification of the fourteen-leaf frontier

The frozen-exit partition experiment 46214426510 succeeded (job 141195149369, 9.19s): 11 raw partitions, nine products, two product caps, zero new classifications. Do not repeat unchanged. Both seven-case replay 46215191603 and kernel matrix 46214233607 still queued when inspected.

W2-CX independently found seven further protections in the 12-case candidate residual list. For the three short-exit P variants, use mutually inductive binary/recurrent R and shield-stable C, with D=S P(S H), B=SS, V=S B, Q=S V. R ::= V D | V R | Q R | C. C ::= R R | D R | (B R) C | S C C | C K | finite opaque P R K pre-exit phases. K ::= (S H)R. O includes pure terms, H, S H, D, R, C, K, B R, S C, S R, and S R C, plus spine arguments of explicit phases. S R C is an observation only, not necessarily shield-stable. For P=((S(SS))S)(SS) and its head-equivalent, add R ::= (B V)R | S R(V R), whose head contraction connects the two; this models the distinct F argument in the short macro exit. Exact independent audits passed for all three, raw states 40/47/51, minimized 20/24/25; zero accepting bad states or observation crossings. Six witnesses enter at depths 3 or 4. The fourth grammar uses U=S^4 D for P=(SS)S, R ::= U | R R | C, C ::= (R R)R | C O | D C | P C K | S C(S C)K | the four unary-wrapper head phases of U R R including the terminal D-headed phase; K ::= (S H)C. O includes all shorter unary wrappers of D and S C K, S C. Four layers guarantee that the next D argument has a two-application R spine; two or three layers with unrestricted R failed head closure. Raw 43 states, quotient 26, zero violations, one entry at depth two. Exact seven records FRONTIER14_TYPED7.json commit c3726397067b44a0d5aea8e51658aac6aa6fca9a.

W2-CY solves the five remaining instances independently with a two-layer typed recurrence. Set P=(SS)S, D=S P(S H), W=S D, U=S W, B=SS, V=S B, Q=S V, F0=B V U, F1=S U(V U). R ::= S P U | U R | (S U)R | S R R | J | Q U | V R | F0 | F1 | (V U)R | (B R)(U R). J ::= R R | J O | D J | P J K | S J(S J)K | W R J | P R R | S R(S R)R | (B R)J | S J J | V R R. K ::= (S H)J. O contains Pure, H, S H, D, W, U, S U, R, J, K, S J, S J K, S R, B R, W R, V U. The critical distinction is that (V U)R and (B R)(U R) belong to R, not J: a broadly-applicable J must remain closed under safe trailing observations, including K. The entire finite grammar has 48 raw states and a 26-state quotient; exact independent observation audit has zero violations. All five cases enter after 2,4,3,5,4 head contractions. Exact records FRONTIER14_TYPED_FINAL5.json commit d13ed091362ebdb80d3ef7749a7e93e1e67b6835.

**Consolidated independent check:** read all three persisted witness datasets (pure-operand7, typed7, final5); verified the 19 distinct inputs exactly equal the 19-case Rust-confirmed residual list; validated all transition dimensions and ranges, independently recomputed full head/argument/bad-head closures for eight distinct minimized automata, and replayed every concrete contextual contraction path and accepting entry. All passed. Maximum witness depth five. Consolidated machine/witness records FRONTIER14_FINAL19_CERTIFICATES.json commit ca4a815a9738af70041280b271357b081cc9551d. Therefore candidate accounting is 6,317,434 exposed + 372,956 computationally protected = 6,690,390, zero remaining unknown at 14 leaves in independent exact audits. Keep historical Rust-replayed count 372,937 protected / 19 unknown until the combined Rust run completes. No claim of a general decision procedure or S universality proof. Combined Rust source ad6088056b995ee8182cf2957e7566c6138b40d3 reproduces all eight grammars, audits raw and quotient, replays all 19 inputs, requires hits=19, exports exact machine/path logs. Earlier targeted tests preserved. All new Lean declarations remain unverified; individual proofs and manuscript consolidation are next, not increasing the size frontier before verification.

## W2-CZ — manuscript and exact proof-export reconciliation

Reconstructed all 183 initial compact marked trees from the exact Rust Debug input file (preorder origin), recovered the 97-case baseline from CI 46209731269, then parsed every persisted intermediate residual set (84,65,41,26,24,19,12,5,0). Checked every tree has exactly thirteen S leaves and one H, every set has the recorded unique cardinality, each set is a subset of its predecessor, and every removed tree is accounted for exactly once. Reconciled all individual exported machine-and-path files against these disjoint stages. Result: 183 disjoint classifications; 82 individually exported machine/witness records (43 direct + 15 suffix + 5 prefix + 19 final), 101 earlier replay-only records (86 initial extensions + 13 compositional lifts + 2 tower/shield). Ledger FRONTIER14_CLASSIFICATION_LEDGER.json commit e11c04ed0a5d1517117a7c4ddfdba74e8180d5d8; exact unexported proof backlog FRONTIER14_PROOF_BACKLOG101.tsv commit b495f2fa0104b621726d2b6f142620e9ccffd930. This is a set/accounting verification, not a new exhaustive sweep or a proof for each earlier case.

Generated remaining 12 Lean protection declarations using five shared audited machines, with full relation closure rechecked and every concrete path replayed. Frontier14TypedDraft.lean.txt commit 069cf5fddb71dd35053e3bd40ea81644f3603587. All 82 individually exported instances now have draft declarations; none of the new fourteen-leaf Lean instances is yet kernel verified. To avoid further queue pressure, these additional drafts are not yet added to the queued 63-instance matrix. Both combined Rust replay 46216449533 and matrix 46214233607 remained queued during this turn, as did earlier seven-case replay 46215191603 at initial inspection. Do not duplicate retries.

Manuscript paper/regular-separators.tex commit fef587188db6583b6d7652c8597f13cf76e3876f now includes the fourteen-leaf sweep, disjoint increment table, greatest abstract observation-safe predicate argument, exact final typed recurrence grammar, candidate vs Rust-confirmed totals, 82/101 proof-export distinction, and explicit verification limitations. LaTeX source persisted but not yet compiled or visually checked; no publication or prize claim. Next: when runners resume, verify combined Rust and matrix logs; recover individual paths and tables for the exact 101-case backlog (reuse existing generators and observation audits, preserve positive provenance rather than simply repeating reachability booleans); then finish kernel checks and manuscript build. Do not advance to fifteen leaves yet.

## W2-DA — complete individual witness extraction

Seven-case replay 46215191603 job 141197586827 passed (0.03 s), exact source 6fa2bd8ffc3f7fd6a45d4d6e2823e64339bef6ba. Official last completed Rust accounting now 6,317,434 exposed + 372,944 protected + 12 unknown = 6,690,390. Combined replay 46216449533 failed with compile error E0308 at contextual fallback (Option<&tuple> vs Option<(&String,&SymbolicAlgebra)>); source fe4ecd090055eba12a9655921bf4ace32b25e62d fixes mapping, rerun 46217682665 queued. Independent candidate accounting still zero unknown. Matrix 46214233607 started; batch 2 runner shutdown, no theorem error reported and no new instance axiom line; other batches pending. Manuscript run 46216915162 succeeded for the previous paper source; visual inspection and updated paper still pending.

Reconstructed seven D-family grammars from exact Rust productions, T14/tower grammars, eight composition closures (with contextual-preorder dominance) and eight final19 automata. Independently audited all before searching. Bounded hash-consed contextual BFS (depth 10, 512 unfolded leaves, 6000 terms, 45000 DAG nodes) recovered 97 of 101 individual missing witnesses, maximum path depth seven; data FRONTIER14_BACKLOG_WITNESSES.json commit a4e4a164a196c58aca24de6bec98c136f4d923ce. Reconstructed exact 22-state wider-shield grammar, independently audited head/argument pairs 21/160 and recovered direct backlog line 100 (c3cf22d3be0c797258e8faeedd1f9302ed647eda). All 98 paths replayed independently and 17 distinct minimized automata re-audited, combined FRONTIER14_BACKLOG98_CHECKED.json b70f59f950fa0405677e43718e8faa121d53ff1f. Draft 98 concrete Lean instances sharing 17 machines (Frontier14BacklogDraft.lean.txt, 7c6e9256e0fcbd20c436fdeedccbc5e9779f83b5); no kernel verification yet.

Last three lines 14/74/75: independently reconstructed original literal G table, F3 grammar, 24-state tower-observation table and T14 grammar, exact product/union (84/93 states), and contextual-preorder compressed composition closure (65 minimized states, 52 head/744 argument pairs, one nonaccepting bad state, zero crossings). Deterministic complete developments on the symbolic hash-consed DAG with H inert reached accepting states after 1/25/25 rounds. Exact DAGs and round roots in FRONTIER14_BACKLOG_DEVELOPMENT.json (71cbdfbc8160f6695c104d89a80b513edd047a57). Independent topologically ordered graph validation, replay of every round using stored application-node lookup, exact accepting evaluation, and BigInt unfolded leaf counting all passed (FRONTIER14_BACKLOG_DEVELOPMENT_AUDIT.json, 8ad0a3f2731f87e4085b62bbf44288d5b522e196). Case 14: 16 leaves, 14 DAG nodes, accepting state 4. Case 74: 89-digit unfolded leaf count (~2.62e88), 20461 DAG nodes, state 36. Case 75: 78-digit count (~1.61e77), 16438 DAG nodes, state 36. The earlier development file's entryLeaves field is a saturated diagnostic at 1e15, not exact; use the audit file's decimal exact counts instead. The proof is computational, using complete development and the existing generic confluence/protection results; a formal compact-DAG checker is not yet written. Never unfold the large terms in Lean.

The exact ledger now has per-instance machine/witness references for all 183 original residuals (180 explicit contextual paths and 3 compact development witnesses). Updated ledger commit 6f09c61397dcca7e6b49f70ca7a8805429ab0499. All 180 contextual instances have Lean drafts, 3 compact ones require formal reflection or a proven compressed evaluator/development checker. No general universality result; no new Lean instance verified. Next prioritize Rust CI recovery, formal compact-DAG verification, staged shared-machine proof replay, updated manuscript and proof review; do not start fifteen leaves. No new external submission.


## W2-DB — Rust completion, first kernel proofs, compact parallel circuits

Corrected combined replay run [46217682665](https://github.com/sguzman/lemora/actions/runs/46217682665), job 141205355494, source fe4ecd090055eba12a9655921bf4ace32b25e62d, passed one test (0.05 s), 19 hits, zero unknown. All eight raw and quotient observation audits passed (raw counts 82,121,37,40,47,51,43,48), all 19 entry path logs exported. The staged full fourteen-leaf computational census is now confirmed by Rust across the successive replays: 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent single-origin markings. This is not a general decidability or universality theorem, nor an exhaustive kernel proof. Batch 3 of matrix 46214233607 (job 141194534730) passed with ten exact printed axiom lines, f14Direct11–15 certificates and protection theorems, each [propext] only. Five new fourteen-leaf Lean protection theorems verified. Batches 2 and 5 interrupted by runner shutdown signals, no proof error reported; other jobs queued or active.

All three compact development witnesses transformed into topologically ordered parallel proof circuits, each row naming source/target DAG node IDs and earlier proof row IDs, with four constructor tags S, H, app congruence, and S-root parallel contraction. Shared subproofs memoized by source node ID. Independent checker replays all local shape/premise constraints against persisted DAG and exact round-root chain: line 14 8 rows (1 root,5 congruence), line 74 15,826 rows (2,732 root,13,092 congruence), line 75 12,603 rows (2,312 root,10,289 congruence). Circuit data FRONTIER14_PARALLEL_PROOF_CIRCUITS.json commit cb1c9d7bb952f24b2fa9cc71278a6147fa53cb2d, audit FRONTIER14_PARALLEL_PROOF_CIRCUITS_AUDIT.json commit 21b067e17b153a9637db3ae78f28dc70df3997a9. Local soundness follows from corresponding existing Parallel constructors; previous row induction establishes all inferred parallel pairs, then parallel_sequential and symbolic_steps_trans compose the chain. Draft generic Lean model with well-founded graph denotation, local row validation, prefix-induction soundness, finite state label soundness and accepted-chain protection theorem: CompactParallelDraft.lean.txt commit 4e39a204799f17d61a8815d8f6afcc1a6bb68720. This draft has NOT been compiled; executable index checker, concrete arrays/labels, reflection proof and rejection controls remain. Do not reduce expanded DAG terms in kernel decision procedures.

Reviewed user-provided Forage409 (same pinned commit), Predictive Universe companion pinned 47edfaa400209dee85837e032dec0620915004e5, Waldmann 1998 and bibliographic extended article 2000; source-specific hypothesis distinctions and research implications recorded in CONTROLLER_AUDIT.md commit 8dadfe03212daac4d0f7dee11ead668d54a9a1fa. Predictive Universe Appendix F autonomous and decidable-path obstructions are directly relevant to every-maximal-path scope. Selected controller theorem not automatically intrinsic; no independent external proof replay, code copied, prize adjudication or claim of invalidity. Preserve separate selected, ordinary fixed-order, unrestricted existential and every-maximal-path definitions. Finish frontier verification before extending.


## W2-DC — executable compact witness validation and reflection integration draft

Matrix run 46214233607 batches 1 and 4 succeeded (jobs 141194534772/141194534776), ten f14Direct1–5 and f14Direct16–20 certificate/protection pairs emitted twenty axiom lines all [propext]. Together with batch 3 there are 15 individually Lean-verified residual protections (30 axiom lines). Batches 2 and 5 failed on runner shutdown, batch 6 active, others queued; no claim of proof error or success for unfinished jobs. Generic compact soundness run 46218860969 still queued. Do not issue duplicate retries while queued.

Prepared CompactParallelReflectionDraft.lean.txt commit 42600f54deafd1a0de97c3383d38af21c698dd10: decidable local row and label checks, sound bounded range checker, explicit connected proof-row chain checker, and theorem reflected_protection with input binding and accepted finite state. Mathematical denotation is used only in soundness lemmas; concrete decisions check finite indices and labels. Not compiled. The 65-state observation table and smallest compressed case14 integration draft CompactParallelCase14Draft.lean.txt commit b86dc6af86c5952b7730a2a332283ebf4389ed9c uses exact graph (14 nodes), 8 parallel proof rows, local input denotation equations, finite row/label checks, and two false-check examples. Its expensive machine root/left/earlier obligations split first-coordinate goals before decide. This is an unverified tactic draft, not evidence of kernel checking. Only after generic proof run completes, stage reflection and case14 test; fix compilation or resource problems before generating the large concrete Lean arrays.

Exported dependency-free TSV fixtures from exact persisted DAGs/circuits with per-node finite evaluation labels: compact-witnesses/machine.tsv cba1d82208ee68f5667e204f54f3080e2c6f1e95; case14.tsv a7c9348e945e1b69a930762e76d5babb5583eece; case74.tsv 9a28af7008a5ab1a1c9bf9ea31250abdc0ec6a41; case75.tsv 2b9087388f41c9ed03a22f8088a178c2d0466d2e. Rust test module search/src/compact.rs 8d6f49ef3c6ac2a0f72f63ebc98114eff156c8f4 checks actual machine observation audit, topology, all per-node labels, exact small input from original backlog, all local parallel inference rules and premise ordering, chain continuity and accepting goal. No unfolded traversal except matching the small supplied input. Nine rejection controls per instance cover wrong input, graph cycle/forward edge, corrupted state label, forward proof reference, forged root result, invalid chain index, missing chain, wrong goal, nonaccepting machine. Registered module 89e0b105295d07a74f5d132a6be4f39445848cd3, final integration 74dfebff72d7bdf1f0d5a95ff42866e306ce93f4 runs all three compact fixtures alongside final19 replay; CI 46219226137 queued. Earlier intermediate source commits triggered workflow runs; use exact final source run rather than claim intermediate outcomes. Executable Rust test and negative controls are not yet run-confirmed.

Manuscript regular-separators.tex commit 4372bb38db40f009c1caf568707483a09362d8e1 refreshed complete computational census, 15 kernel instances, compact circuits and controller-scope comparison to both pinned external developments. Latest manuscript build/visual inspection pending. Totals unchanged: 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 (staged Rust confirmed); 15/183 Lean-verified, 165 other concrete drafts and 3 compact cases pending. No claim of exhaustive Lean classification or general universality. Next inspect exact compact and matrix logs, complete generic reflection/actual case14, then shard larger input arrays and bounded checks if needed. No fifteen-leaf expansion or unverified submission.


## W2-DD — correct compact proof elaboration and group the remaining explicit proofs

Matrix batch 6 (job 141194534768, run 46214233607) succeeded: f14Direct26–30, ten exact axiom lines all [propext]. Total 20 individually kernel-verified protection instances (batches 1,3,4,6); 160 other explicit drafts, 3 compressed cases pending. Batches 2/5 remain runner shutdown failures; batch 7 running and others queued. No new classification count.

Generic compact Lean job 141208917001 (run 46218860969) actually ran and failed with two elaboration errors: ValidRow root pattern binder s resolved to the opened Term.s rather than Nat; chain endpoint equality for nonempty list did not simplify. labels_sound independently emitted only [propext, Classical.choice, Quot.sound]; other dependent axioms included sorryAx because of the failed declarations, hence no complete generic verifier claim. Corrected binder sid and explicit nonempty endpoint equality (source c881faf1909aa0fa0d6da154f1a2c3128588b87f, branch research/frontier14-compact), rerun 46221388724 queued; main computational branch draft synchronized ea64ddaf8cff872f9627bc4379ed5e7e2593c6c5. Actual Rust compact replay 46219226137 still queued. Reflection and case14 drafts remain uncompiled and unstaged until generic soundness checks complete.

Remaining 117 explicit theorem drafts (7 operand, 12 typed, 98 backlog) reorganized by actual certificate dependency and exact normalized declaration identity, with four duplicate operand certificate bodies eliminated. Initial grouping by declaration adjacency was incorrect for three interleaved typed cases; caught by independent binding audit and corrected before staging. Final source Frontier14Shared117.lean.txt e415f412222c3eb1a96a02a0ac6f02e4535c5, manifest FRONTIER14_SHARED117_MANIFEST.json a115f98f51e78e8af08f423bff78b73e3e421f10. Independently re-read all 117 original input definitions and actual certificate references, checked exact preservation, one certificate per group, no duplicate theorem names, four aliases only for identical certificate bodies; all passed. 25 distinct groups, 12 proposed verification batches by greedy descending state-count cubed proxy (not runtime forecast), max parallel 3 recommended. Plan FRONTIER14_SHARED117_BATCH_PLAN.json 12a0f305ead014e56f82ef4565cf8ed78208f348. No new shared-batch CI submitted yet to avoid runner pressure; prepare separate branch/workflow once current matrix has drained or can be replaced without losing verified results.

Next inspect compact generic and Rust results, then stage reflection and smallest real case14. For ordinary matrix failures, retry failed jobs only after run completes and retain exact success logs. Stage shared117 payload by group IDs with exact expected axiom names and counts, avoiding rechecking identical machine tables per instance. No larger frontier or external prize/submission claim. All 183 residuals have independently audited witnesses, Rust census complete (0 unknown), 20 kernel verified only.


## W2-DE — generic compact soundness verified; reflection integration staged

Corrected compact Lean run 46221388724, job 141216655621, exact source c881faf1909aa0fa0d6da154f1a2c3128588b87f passed. All five exact axiom lines inspected: local_sound [propext, Quot.sound]; circuit_sound and labels_sound [propext, Classical.choice, Quot.sound]; chain_sound [propext]; accepted_chain_protected [propext, Classical.choice, Quot.sound]. No forbidden axiom or elaboration error in this successful run. This is generic mathematical soundness of well-founded DAG denotation and local parallel-inference, prefix, label and chain lemmas, not concrete compressed instance verification.

Prepared low-cost marked-tree smoke fixture CompactParallelSmokeDraft.lean.txt (cd0ebced7ae6ec0ed0fda3d82f18dc1054e08f91, synchronized correction 508eb9a3b23cee6a4ec1b4aef84f795ad6ed97e7). Independent exact audit of its 7-state automaton found 2 head/18 argument pairs, one nonaccepting bad state, zero crossings. Input S (S S S S) H; one contextual parallel contraction inside first spine argument, 10 graph nodes, 5 proof rows (leaf, native S contraction, two congruence levels), accepting state 5; independently checked labels and local proof shapes. Six Lean negative-control propositions target forged root, forward proof dependency, endpoint bound, missing chain, out-of-range chain and corrupt label. Appended reflection framework and smoke fixture to successfully verified generic source on research/frontier14-compact, exact commit 3352e8da83556f719c1fa8588eb89046dc9f4e46, run 46221991589 queued. Check all 12 printed axiom lines and the six rejection controls after completion. Smoke is not yet kernel verified and is not one of the 183 original residuals. This isolates reflection elaboration from costly 65-state table verification; after passing, stage the actual case14 witness, then large sharded arrays. Existing Rust compact run 46219226137 queued.

Shared117 exact axiom-inventory audit caught four duplicate print commands referring to the same deduplicated operand certificate. Removed only duplicate print lines (not proof declarations), corrected payload d81380f0f7f656ac5e728abd6fbedf08db9026b1 and manifest 6b24649ca23d8393ea445eede25cf125dd0a9e0e. Exact per-batch inventory FRONTIER14_SHARED117_EXPECTED.json c22855d710a7c131930a1b979ef55944d1910853: all 25 machine declarations and 117 entry/protection pairs, 259 unique axiom names, 12 batches, complete source selection validated without running Lean. Draft workflow Frontier14Shared117Workflow.yml.txt 8809a7108dff769c15ff97f8ad5778703e3bd113 checks source inventory against manifest, invokes Lean, checks all expected printed names, rejects forbidden axioms and preserves logs. Not activated; stage on separate branch when previous matrix backlog drains. No extra shared117 jobs submitted.

Original matrix 46214233607 still 20/183 individually Lean-verified (batches 1/3/4/6), 2/5 interrupted, 7/8 active, others queued at last inspection. No new instance verified this iteration. Computational census unchanged and complete. Next inspect reflection/smoke and Rust jobs, actual compressed case14, then shared117 rollout after matrix drain. No larger frontier or general universality claim.


## W2-DF — overnight verification recovery

Original matrix 46214233607 finished with six successful batches (1/3/4/6/11/12). Batches 11 and 12 added f14Suffix51–58 and f14Prefix59–60. Archived exact successful axiom inventories for all 30 protections (70 unique lines, only propext/Classical.choice/Quot.sound or no axioms) in FRONTIER14_KERNEL_VERIFIED30.json b8c5d589212a30fe54ab009993761fab4fc1d5b9. Batch 2/5/7/8/10/13 logs report runner shutdown or cancellation; batch 9 cancelled and its log download returned HTTP 404, so exact cause not confirmed. No additional proof verified from failed or cancelled jobs. Requested rerun of failed jobs only, tool confirmed success; latest attempt lists 7 unsuccessful original jobs restarted/queued and 6 successes retained. Do not retry while active.

Rust compact source 74dfebff72d7bdf1f0d5a95ff42866e306ce93f4 run 46219226137 job 141210021862 succeeded: final19 hits=19, unknown=0; line 14 nodes=14 rows=8 rounds=1 final=4; line 74 nodes=20461 rows=15826 rounds=25 final=36; line 75 nodes=16438 rows=12603 rounds=25 final=36; all nine rejection controls for each case completed. This verifies the executable Rust compact checker, not the concrete Lean reflection proofs.

Reflection smoke run 46221991589 job 141218535872 failed: Decidable ValidRow split under let binder, missing rfl after rewriting smoke input, and opaque smokeMachine.accept instance synthesis; three row-check goals also failed to reduce as consequence. Generic compact soundness five axiom lines remain good; labelCheck_sound, checkRange_sound and checkChain_sound also emitted only standard axioms, but rowCheck_sound/reflected_protection/smokeProtected had sorryAx from failed elaboration. Corrected explicit case split on rule followed by simp only/infer_instance, restored rfl for input equality, changed acceptance goal to smokeAccept before decide. Source 0f58fe2052e3ad7e3badd629033541c129746e06, new run 46272218087 active. Synchronized reflection and smoke draft files 9af75cbfd7e5aaf6d4b88641124de773299a773c and ff49b5a3094b646c11203b66f180f665a15496eb. Not yet verified. Inspect actual logs, then actual 65-state case14.

Activated previously audited shared117 workflow on separate research/frontier14-shared117 (base 6489f3b80af33eba988dd21340622d78145f78c6), exact payload c2fc3d08290ebe8d2c3a12c2fdcfd700e1b172e8 and expected inventory ddf21563054df6c75143992a8e506346e6be7158; workflow da64198b1017c7a57459288d7dabb8ff0855f7d3, run 46272274270 queued. Max parallel 3, 12 batches, 25 machines, 117 instances, 259 unique expected axiom declarations; no new proof count until successful logs. Original matrix retry and new matrix may compete for runners; no duplicate further submissions.

Current computational census unchanged: 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390. Individual original residual proofs 30 verified, 150 other explicit drafts in matrices (33 original, 117 shared), 3 compact instances pending. Next inspect queued verification, finish reflection and case14, prepare sharded large case circuits after successful smoke. Main unchanged; no larger frontier or general universality claim.


## W2-DG — reflection kernel verified; large witness shards prepared

Corrected reflection/smoke run 46272218087 job 141375451412 exact source 0f58fe2052e3ad7e3badd629033541c129746e06 succeeded. Inspected all 12 printed axiom declarations: generic five remain valid; rowCheck_sound and labelCheck_sound axiom-free, checkRange_sound [propext, Quot.sound], checkChain_sound and reflected_protection [propext, Classical.choice, Quot.sound], smokeMachine [propext], smokeProtected [propext, Classical.choice, Quot.sound]. Six malformed-certificate smoke propositions checked in the same successful compilation. No sorryAx or native axioms in these declarations. Smoke is NOT an original residual. First real 65-state case14 staged with explicit concrete acceptance elaboration, compact branch source 0866cc626fe3fd58827487ec130f7d43e92aa398, CI 46274089997 active (job 141381295127); synchronized draft eaa1ab230f3a947b697a900dad81f17625aa9ee7. No concrete compressed instance yet kernel verified. Existing workflow checks five generic names and rejects forbidden axioms; inspect all 14 actual printed lines including witnessMachine and case14_protected before claiming success.

Prepared fixed 128-entry bounded range aggregation lemma and 129-entry partial-block smoke/negative controls in CompactParallelBlockDraft.lean.txt d9608d376a6afd703d2b40e98b2d28bc23702ee2; draft not compiled. Two larger concrete fixtures exported as 256-entry arrays selected by quotient/remainder, 128-entry decision obligations, small original input denotation and exact proof chain; no expanded final terms. Case74 Graph/Rows/Proof commits 874607485813375690d49e1c5b5ffcd84699965d, 79a36ff359e5763c9a4c03de31cd263736878082, 4d2ff9bf721f7b507d387ced3845e4cb7e569e62; case75 272dc18a3d6b262f86747a1d1cc00c5c29801eab, 8e554a5089807fa34e236acb5be0b1805a161b44, a79ed66bed9a788573d03a4508671d8c3ca495a3. Manifest compact-witnesses/LEAN_SHARD_MANIFEST.json 941b0e79bffb3fc71f6f821487e13b623f7b3351. Independently re-read every saved data shard and checked exact graph, each parallel row including root intermediate node IDs, every finite label, chain and all bounded ranges against original datasets. Audit compact-witnesses/LEAN_SHARD_AUDIT.json f2228679922936aacb79cc589de7c4bd3a72d3c1. Case74 20461 graph nodes, 15826 rows, 124 row + 160 label checks; case75 16438 nodes, 12603 rows, 99 row + 129 label checks; total 512 block obligations. Data audit passed, not Lean compilation or proof verification. After case14 completes verify block lemma/smoke and then stage larger cases individually; expect resource risk from 65-state table obligations and array access under kernel decide. Do not duplicate queued jobs.

Original matrix retry 46214233607 batches 8/10 interrupted by runner shutdown again; 2/5/7/9 still running, 13 completing at last observation. Shared117 matrix 46272274270 batch 3 interrupted by shutdown, 1/2/4 active, rest queued. Do not retry failed jobs until active attempt finishes. Count remains 30 verified original protections; all 183 independently witnessed and complete Rust census. Manuscript updated to exact current state (157a1715b8442a182432f0d4e7161306de7e94a5); new source build/visual inspection pending. No larger frontier or general universality claim.

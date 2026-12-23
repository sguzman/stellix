# B10 — Single-hole automaton reduction

## Scope and overlap

B10 reduces regularity of the unbounded predecessor language `B = Pre*(G)`
to its one-hole restriction. The reduction is now proved in Lean. Classifying
that one-hole language, and therefore deciding regularity or separator
completeness, remains open.

## A context-lifted infinite family in B

The exact `G₃`-but-not-`G₂` one-hole boundary witness found by
`search/examples/b10_one_mark_preimages.rs` remains a boundary witness under
arbitrarily many wrappers `L(t) = S t`. If its source and target are `x₀` and
`y₀`, define `xₙ = Lⁿ(x₀)` and `yₙ = Lⁿ(y₀)`. The one-step relation lifts
through each wrapper, so `xₙ → yₙ`. In the exact minimized G₂ algebra, the
ordered state pair reaches `(3,98)` after one wrapper and is fixed there:
state 3 rejects the source and state 98 accepts the target. Thus for every
`n ≥ 1`, `xₙ ∉ G₂`, `yₙ ∈ G₂`, and `xₙ ∈ G₃` but not `G₂`, hence `xₙ ∈ B`.
The terms are pairwise distinct because each wrapper adds one S leaf. The
replay's exact G₂
construction and `path_to_accept` also found a two-step G₀ path for a target
in the fixed cycle. This proves an infinite family of B members outside G₂;
it does not imply B is nonregular.

The opposite wrapper `R(t) = t S` instead reaches fixed pair `(3,3)`, with both
components rejecting in G₂, so this experiment proves no B membership for
that family. Offline replay of `b10_one_mark_preimages` reproduced both pair
cycles while exact G₃ materialization and its compressed variant each hit the
20,000-summary cap. The finite G₂ pair cycle, direct one-step checks, and
cap result are recorded separately; the cap is not treated as a language
verdict.

## Exact finite-stage witnesses beyond G₃

The same executable now enumerates inverse contractions at every subterm of
the 16-leaf G₃-but-not-G₂ source. A target subterm of shape `(a z) (b z)` is
expanded to `((S a) b) z`, then embedded at its original tree position. Two
resulting one-hole terms are in `G₄` but not `G₃`: each contracts to the known
G₃ source, rejects in G₂ itself, and every direct reduct rejects in G₂. The
last two checks are the exact characterization of nonmembership in G₃. A
breadth-first concrete replay finds shortest paths of exactly four reductions
to G₀ for both witnesses.

Expanding those G₄ witnesses once more yields two one-hole witnesses in `G₅`
but not `G₄`. Their positive paths to G₀ have shortest length five. For the
negative side, the replay computes `G₃` membership from G₂ acceptance of the
term or any direct reduct, and `G₄` membership from G₃ acceptance of the term
or any direct reduct. Thus the filter for the G₅ witnesses is exact without
materializing the capped G₃ automaton. This establishes strict growth through
`G₅` on the one-hole alphabet; it does not show that growth continues forever
or that the union B is nonregular. The complete offline replay command remains
the `b10_one_mark_preimages` command below; its full G₃ materializers still
report the 20,000-summary cap.

One further inverse-redex step yields a one-hole `G₆`-but-not-`G₅` witness
with a shortest six-step path to G₀. Its nonmembership in G₅ is checked by the
same exact recurrence over the G₂ automaton, now through four additional
contractions. A direct inverse expansion of this G₆ witness produced no
`G₇`-but-not-`G₆` witness. We then formed all 1,052 distinct contextual targets
of the known G₆ witness using pure one-hole contexts with one through seven
added S leaves, retained the targets that the exact depth-six checker places
in G₆, and checked every inverse expansion of those targets. This finite
screen also produced no G₇ witness. These are scoped search failures only;
they do not show `G₇ = G₆` or that the predecessor chain stabilizes. The next
step was to enlarge the context family and continue the exact finite-stage
search.

Extending the same exact search to contexts with up to nine added S leaves
produced 12 one-hole `G₇`-but-not-`G₆` witnesses, each with shortest distance
seven to G₀. Inverse expansion of those witnesses produced one `G₈`-but-not-`G₇`
term at shortest distance eight. Direct expansion of the G₈ term and all of its
left/right unary S wrappers through ten levels found no G₉ witness. A broader
screen applied all pure one-hole contexts with one through five added S leaves
to the G₈ term: 268 distinct resulting terms passed the exact G₈ membership
check, and their inverse expansions yielded 35 one-hole `G₉`-but-not-`G₈`
witnesses, each with a shortest nine-step path to G₀. Membership at each
finite stage is checked exactly by recurrence from the G₂ automaton plus
concrete successor enumeration; these remain finite stage results, not a
regularity conclusion. Direct inverse expansion of the 35 G₉ witnesses then
produced seven one-hole `G₁₀`-but-not-`G₉` terms, each with a shortest ten-step
path to G₀. The negative check is exact through G₉, and each positive witness
contracts in one step to a verified G₉ term. This finite stage growth still
gives no global stabilization or regularity conclusion.

The same exact direct inverse-expansion check then found two one-hole
`G₁₁`-but-not-`G₁₀` witnesses, each with a shortest eleven-step path to G₀.
Direct inverse expansion of those two G₁₁ terms found no G₁₂ witness. This
does not imply `G₁₂ = G₁₁`. An initial context-based follow-up using contexts
with up to three added S leaves was stopped after more than ten minutes in
the exact depth-nine membership filter and produced no result. We then added
a memoized exact stage checker with a 100,000-entry cache bound and retried
contexts with one or two added S leaves. Ten distinct contextual targets
passed the G₁₁ check; inverse expansion produced two one-hole G₁₂-but-not-G₁₁
witnesses, each with a shortest twelve-step path to G₀. The run used 49,877
memo entries and completed offline. The failed larger-context attempt remains
an incomplete computation, not a negative result. Next increase the context
bound with the memoized checker and continue the stage search.

Direct inverse expansion of the two G₁₂ witnesses then produced two
one-hole `G₁₃`-but-not-`G₁₂` witnesses. Exact stage membership rejects each
candidate through G₁₂, and concrete BFS verifies a shortest thirteen-step path
to G₀. A follow-up screen for additional G₁₃ witnesses contextualized the two
G₁₂ terms with one or two added S leaves; that exact depth-ten filter ran for
over fifteen minutes without returning and was stopped. It yields no result
for the context screen, but does not affect the two completed G₁₃ witnesses.
Direct inverse expansion of the two G₁₃ witnesses then produced one
one-hole `G₁₄`-but-not-`G₁₃` witness with 32 leaves and a shortest path of
fourteen contractions to G₀. Its negative stage check is exact through G₁₃
using the G₂-based recurrence, and its positive check contracts to a verified
G₁₃ witness. Expanding this sole G₁₄ witness once more produced no G₁₅
witness by direct inverse expansion. This is a bounded miss for that direct
frontier only; it does not imply stabilization. A further exact screen put the
G₁₄ witness in both one-extra-S contexts. Both contextual terms passed the
G₁₄ recurrence filter, but their direct inverse expansions produced no
G₁₅\G₁₄ witness. The recursive depth-twelve membership filter reached its
100,000-entry cache cap. Replacing that query path with breadth-first
reachability and a global visited-term set completed the exact search: each
distinct term is processed at most once, at its shortest rewrite distance.
The one-extra-S subset still has two G₁₄ targets (including the base witness)
and no G₁₅\G₁₄ predecessor. With one- and two-extra-S contexts, five distinct
targets pass the exact G₁₄ check, and inverse expansion yields one 34-leaf
one-hole G₁₅\G₁₄ witness. Its shortest path to G₀ is exactly fifteen
contractions. The witness appears only when the two-extra-S contexts are
included. Direct inverse expansion of it produces one one-hole G₁₆\G₁₅
witness, also 34 leaves with shortest path 16; expanding that witness once
more produces one G₁₇\G₁₆ witness with shortest path 17. Every candidate is
checked outside its preceding stage by complete BFS through the corresponding
finite depth, with direct one-step links and one-hole counts asserted. These
finite-stage results do not prove unbounded growth or nonregularity. The
earlier recursive one-or-two-leaf attempts, including the 250,000-entry cache
trial, remain documented as incomplete experiments superseded by the
completed BFS replay. Direct inverse expansion of the G₁₇ witness produced no
G₁₈\G₁₇ witness; this is a miss on that direct frontier only and does not
imply stabilization. Next contextualize the G₁₇ witness with wider bounded
contexts or seek a context-separation argument; no global regularity
conclusion follows from the finite witnesses.

The exact one-extra-S context screen around G₁₇ completes with two G₁₇
targets (including the base witness) and no G₁₈\G₁₇ predecessor; direct
expansion consequently finds no G₁₉ candidate. A wider one-to-two-extra-S
G₁₇ screen was attempted with full-tree BFS (about 28 GB RSS), compact-key
layer-frontier BFS (about 39 GB RSS), and hash-consed DAG BFS. The DAG replay
used both `--context-up-to-2` and `--g17-context-up-to-2`; it reproduced the
five G₁₄ context targets, then one 34-leaf G₁₅\G₁₄ witness (shortest distance
15), one 34-leaf G₁₆\G₁₅ witness (distance 16), and one 34-leaf G₁₇\G₁₆
witness (distance 17). Direct G₁₈ expansion again found none. The DAG process
was then killed with exit status 137 at about 31 GB RSS, before returning the
G₁₇ context summary. At that checkpoint the two-leaf G₁₇ extension was
unknown. The boundary-split result below supersedes that status.

A sound shortcut now lifts a verified 17-step path through each fixed
context, checks every lifted edge with the one-step relation, and tests the
lifted endpoint in G₀. This gives exact positive G₁₇ certificates for the
one-leaf context `S[·]` and three of the six two-leaf contexts:
`(S S)[·]`, `(S[·])S`, and `S(S[·])`. It does not classify the other three
two-leaf contexts, whose single lifted paths end outside G₀. The complete
one-leaf screen independently shows `[·]S` is not in G₁₇. A full replay with
the shortcut and exact fallback was killed (exit 137) before its two-leaf
summary, at about 27 GB RSS. The boundary-split replay below later classified
those contexts. Use
`--g17-lifted-context-only` to reproduce the four positive path certificates
without invoking the exhaustive fallback; its printed path misses are not
negative membership results.

For the three remaining two-leaf contexts, an intermediate screen enumerated
reductions strictly inside the original G₁₇ seed while holding the outer
context fixed, checking each result in G₂. The initial 100,000-root cap was
reached in all three searches. Raising the cap to 250,000 let each search
finish completely through 15 additional steps with no G₂ endpoint. This
excludes paths whose contractions all stay inside the original seed, but by
itself does not cover redexes crossing the context boundary. The exact
boundary-split replay now covers those as well.

### Complete G₁₇ screen through two added S leaves

The boundary-split search partitions every path at its first contraction
outside the fixed context. It exhausts all internal-only prefixes through 15
steps, then searches each boundary successor freely for the remaining depth.
For each of the three unresolved two-leaf contexts it completed with
`Some(false)`: 133,568 internal roots, 14,191 boundary successors, and 14,191
completed suffix searches. The inner-root cap was 250,000, the suffix-root
cap was 100,000 per query, and the boundary-query cap was 30,000; none was
reached. Thus `[·](S S)`, `([·]S)S`, and `S([·]S)` are outside G₁₇. Combined
with the four lifted-path certificates and the exact one-leaf result, the
bounded family has exactly five G₁₇ targets including the base witness.

The exact command was:

```sh
nix develop .#search -c cargo run --offline --release \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b10_one_mark_preimages -- --quick-stage-witnesses \
  --context-up-to-2 --g17-context-up-to-2 --g17-boundary-split-screen \
  --g17-inner-root-cap=250000 --g17-boundary-query-cap=30000
```

A combined replay repeated this exact context classification, asserted five
targets, and began checking their immediate predecessors for G₁₈\G₁₇. It was
killed with exit status 137 at about 31 GB RSS during exact predecessor
stage-membership checks, before producing a G₁₈ count. No G₁₈ conclusion is
drawn from that interrupted continuation. Next optimize or decompose those
predecessor membership checks, then pursue context separation; this completed
bounded G₁₇ classification is finite evidence only.

Appending `--g17-boundary-split-expand` to the command above asserts the
complete bounded context screen before proceeding to the resource-intensive
G₁₈ check. The earlier internal-only diagnostic uses
`--g17-inner-path-screen --g17-inner-root-cap=250000` and remains a restricted
screen, superseded by the boundary split for these three contexts.

For rapid witness iterations the executable accepts
`--quick-stage-witnesses`, which lowers only the optional G₃ automaton
materialization cap to 1 and still constructs exact G₀/G₁/G₂ and runs the
exact term-level witness checks. The completed one-to-two-extra-S G₁₄ screen
and default one-extra-S G₁₇ screen used:

```sh
nix develop .#search -c cargo run --offline --release \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b10_one_mark_preimages -- --quick-stage-witnesses --context-up-to-2
```

The bounded positive-path screen for the G₁₇ context family used:

```sh
nix develop .#search -c cargo run --offline --release \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b10_one_mark_preimages -- --quick-stage-witnesses \
  --context-up-to-2 --g17-context-up-to-2 --g17-lifted-context-only
```

The incomplete hash-consed G₁₇ extension additionally enabled
`--g17-context-up-to-2`; its exact command and resource cutoff are recorded
above.

| Existing result | What it establishes | Open point for B10 |
|---|---|---|
| `REGULAR_SEPARATORS.md` (W2-A) | Exact finite-algebra one-step relation and a semidecision procedure when a regular inductive separator exists | Whether every unreachable regular event has such a separator |
| `SYMBOLIC_CERTIFICATION.md` (W2-AA) | Analytic single-origin characterization of `Pre*(G)` and equivalence of its regularity/decidability questions to the one-mark restriction | The characterization and regularity transfer are now proved in Lean; the one-mark language's classification remains open |
| W2-W and W2-AD/AS | Unbounded minimum entry distances; a permanently protected seed outside `B` | Neither unbounded distance nor one safe seed proves `B` nonregular; the F3 seed has its own regular invariant |

Prior art remains the exact one-step certificate method and the normalization
results recorded in `REGULAR_SEPARATORS.md`; no novelty claim is made here.

## Finite product invariant

For a finite deterministic algebra `(Q, s0, op, h0)`, each template `t` is
assigned a product state `(e, M)`. `e` is the algebra value after erasing all
holes to `S`; `M` is the finite set of algebra values obtained by retaining
exactly one hole occurrence and erasing all other holes. At an application
with child states `(eL, ML)` and `(eR, MR)`, the transition is

```text
(op(eL,eR), {op(q,eR) | q in ML} union {op(eL,q) | q in MR}).
```

The product state is finite whenever `Q` is finite. Accepting iff every state
in `M` is accepted recognizes exactly the templates whose every one-hole
projection belongs to the original regular language. Hole-free templates are
accepted vacuously by this transform.

`B10SingleMark.lean` proves the recursive projection-state identity and this
acceptance characterization for arbitrary finite algebras. Exact theorem axiom
outputs are:

```text
b10_erase_holes_eval: [propext]
b10_single_mark_states_exact: [propext, Classical.choice, Quot.sound]
b10_single_mark_acceptance_exact: [propext, Classical.choice, Quot.sound]
b10_single_mark_product_state_finite: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` appears. Replay:

```sh
bash scripts/check-lean.sh B10SingleMark
nix develop .#search -c cargo test --offline --locked --release \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  head_shield_independent_marks_exact_audit
```

The focused existing Rust test passed. It exactly materialized the
head-shield certificate's independent-mark product (136 reachable states,
18,496 ordered application transitions), found zero violations of
acceptance-on-all-single-marks, and verified language equivalence between the
certificate and its all-single-mark transform. This finite calculation
validates the existing Rust instance; it is not a Lean proof of the
independence property for `G`, and does not decide `B` regularity.

The module also defines `b10ProjectOrigin`, which retains every residual copy
of one origin label, and proves that this projection commutes with each
symbolic step and hence every finite symbolic path. `b10_eventually_projects`
shows that membership in `Pre*(L)` projects to `Pre*(L)` whenever L itself is
closed under this projection. The step, path, and conditional predecessor
theorems are axiom-free. The specific G projection-closure theorem is now
proved below from the two-group identity.

## Two-group G identity for arbitrary marked templates

Added the exact reachable triple table for the fixed 26-state G algebra.
The offline Rust exporter `search/examples/b10_mark_triples.rs` reproduced
136 reachable triples, all 18,496 ordered application transitions, and zero
acceptance disagreements for the identity
`accept(all) ↔ accept(group A) ∧ accept(group B)`.

Lean now relates every template and every Boolean partition of its hole labels
to this triple closure. `b10_marked_eval_eq_symbolicEval` connects the marked
evaluator to the explicit projections; `b10_two_group_eval_invariant` proves
by structural induction that all such template triples lie in the table
closure; `b10_two_group_projection_independence` states the resulting exact
G acceptance identity. The evaluator correspondence and closure-membership
theorem audit to `[propext]`. The identity's audit includes
`Quot.sound` and generated `native_decide` reflection axioms from the finite
table closure/acceptance checks. No `sorryAx`, `Lean.ofReduceBool`, or
`trustCompiler` appears, but these finite checks are not kernel-only proofs.
A kernel-reduction attempt for the 136 × 136 closure exceeded two minutes and
was stopped; the passing project checker uses the reported reflection proof.

This formalizes the two-group property for arbitrary template syntax and
arbitrary Boolean label partitions. The full W2-AA reverse implication for
`B = Pre*(G)` is now proved below. It does not decide whether B is regular.

## Protected path lifting

`b10_project_origin_lift_step` now proves one-step lifting: when the full
source is safe, a step in its origin projection must come from a matching
full step. The redex spine is preserved by projection; if the projected head
were an erased hole, the corresponding full source would be unsafe.
Induction gives `b10_project_origin_lift_steps`, and
`b10_projected_path_lifts_from_protected` packages this for every path from a
permanently protected source. All three declarations audit to `[propext]`.
This closes the trace-lifting component of W2-AA's converse. The finite
confluence join and endpoint combination are recorded below.

## Fixed G closure and safety certificate

The offline Rust exporter now also emits the fixed G quotient's exact
contextual state-pair closure and unsafe-state set. It reproduces 27 pairs,
zero accepting-to-rejecting crossings, and unsafe set `{3}` with no accepting
unsafe state. The pair list is embedded as `b10GContextPairs`. Lean checks the
root-pair inclusion, left and right context closure, and acceptance
preservation on every listed pair. Together with the unsafe-state checks,
these build `b10GProtectionCertificate`; consequently
`b10_g_accept_permanently_protected` proves every G member permanently
protected. `b10_g_accept_steps` separately proves G forward closure under
every finite symbolic path.

Combining the arbitrary two-group theorem with origin-map equality yields
`b10_g_origin_projection_closed`; `b10_g_predecessor_projects` proves the
forward half of W2-AA for `b10GPredecessor = Pre*(G)`. All declarations pass
`bash scripts/check-lean.sh B10SingleMark`. Finite table theorems use
generated `native_decide` reflection axioms (and `Quot.sound` where finite
indices are selected); the safety construction also inherits
`Classical.choice` from the generic certificate theorem. No `sorryAx`,
`Lean.ofReduceBool`, or `trustCompiler` appears. These are not kernel-only
finite computations.

A direct induction that tried to lift acceptance through an application
context from acceptance of the rewritten child was invalid: acceptance is
not itself context-monotone. The verified proof instead tracks the finite
relation of state pairs generated by root contractions and all application
contexts, then audits acceptance on that relation.

## Reverse-direction protection lemma

`b10_unsafe_has_projected_origin` proves that every unsafe template has an
origin label already present in it whose origin projection is unsafe.
`b10_has_origin_preserved_backward` and its path version show that symbolic
rewriting never deletes the last residual copy of an origin label. These
facts, projection of steps, and permanent protection of G imply
`b10_all_origin_predecessors_protected`: if every present origin projection
belongs to B, then the full template is permanently protected. The new
declarations pass the Lean check; their exact axioms are printed in the
module. This closes the source-protection step of W2-AA's reverse direction.

The offline exporter also checks the zero-origin base: pure G evaluation
reaches 20 states from S, all accepting. The observed states are
`[0,2,5,6,7,8,9,10,11,12,14,15,16,17,19,20,21,22,23,24]`. This is exact
finite closure evidence. `b10_g_pure_table_closed` and
`b10_g_pure_eval_in_table` formalize the closure and all-term evaluator
invariant; `b10_g_pure_table_accepting` and
`b10_g_pure_eval_accepting` prove the all-pure acceptance base. These finite
checks use generated `native_decide` reflection axioms, consistent with the
other explicit table computations.

## Next step

The reverse half of W2-AA's single-origin characterization is now formalized.
`b10_g_accept_from_all_origins` combines the finitely many accepted
single-origin projections using a label-preserving restriction and repeated
two-group splits; its empty-origin case uses the verified pure-G table.
`b10_finite_descendant_join` derives a common descendant for any finite
family of descendants from the same source by induction and
`symbolic_steps_confluent`. `b10_g_predecessor_from_all_origin_projections`
then uses source protection and protected path lifting to establish the
reverse direction, while `b10_g_predecessor_iff_all_origin_projections`
packages the exact equivalence.

Fresh `bash scripts/check-lean.sh B10SingleMark` passes. The finite-origin
acceptance theorem audits to `[propext, Classical.choice, Quot.sound]` and the
existing generated `native_decide` table reflection axioms. The finite join
uses `[propext, Classical.choice, Quot.sound]`; the reverse and iff theorems
inherit the contextual/pure/two-group table reflection axioms as well. No
`sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` occurs. The offline Rust
exporter `nix develop .#search -c cargo run --offline --release
--manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example
b10_mark_triples` passed again: 136 mark triples, 18,496 ordered transitions,
zero independence violations, 27 contextual pairs with no accepting-to-
rejecting crossing, and the 20-state all-accepting pure closure. Two existing
Rust warnings remain in `src/symbolic.rs` (`n` at line 1779 and unused
`frontier_side` at line 2479).

The generic product step was first formalized conditionally. `b10HoleCount` and
`b10_single_hole_projection_count` prove that every element of the projection
list has exactly one hole occurrence. Given a finite algebra recognizing B on
one-hole templates and the occurrence-level criterion
`B(t) ↔ ∀ p ∈ b10SingleHoleProjections(t), B(p)`,
`b10_occurrence_product_recognizes_predecessor` proves that
`b10SingleMarkEval` recognizes B on arbitrary templates. Its state type is
finite by `b10_single_mark_product_state_finite`. The theorem audits to
`[propext, Classical.choice, Quot.sound]`; the single-hole count lemma adds
only `Quot.sound`. The criterion assumption is discharged in the arbitrary-
occurrence result below. No forbidden axioms occur.

The remaining question is whether the one-occurrence restriction is regular,
or has a Myhill–Nerode obstruction. Neither classification follows from the
current characterization or bounded computations.

## Label insensitivity

`b10SameShape` relates templates with identical S/application/hole positions
while ignoring hole labels. Structural induction proves G evaluation is
identical for related templates. A one-step simulation in both directions,
then induction over finite paths, proves `b10_g_predecessor_same_shape`: B
membership depends only on the unlabeled tree shape. The new declarations pass
`bash scripts/check-lean.sh B10SingleMark`; exact `#print axioms` output is in
`.stellix/lean/B10SingleMark.log`. These proofs add no axioms beyond Lean's
propositional extensionality. No forbidden axioms occur. This theorem supports
the completed fresh-label and occurrence-projection bridge below.

## Arbitrary-occurrence criterion and finite product transfer

The unique-label bridge is now complete. `b10FreshOccurrences` recursively
renames hole occurrences, using even labels in the left subtree and odd labels
in the right subtree. Lean proves the freshened template has the same shape and
distinct origins. Since `b10_g_predecessor_same_shape` establishes B's label
insensitivity and shape-related terms have identical single-hole projection
lists, the proved distinct-origin result yields
`b10_g_predecessor_iff_all_occurrence_projections_any` for every template,
including repeated input labels.

Consequently `b10_single_mark_product_recognizes_predecessor` removes the
previous criterion assumption: whenever a finite algebra recognizes B on
one-hole templates, `b10SingleMarkEval` with its all-projections acceptance
recognizes B on arbitrary templates. The product state is finite when Q is
finite by `b10_single_mark_product_state_finite`. This proves the reduction
from regularity of B to regularity of its one-hole restriction. The converse
restriction direction is immediate by restricting a finite tree algebra.
Together these establish the regularity equivalence. They do not classify the
one-hole language, so neither regularity nor nonregularity of B is settled.

Fresh `bash scripts/check-lean.sh B10SingleMark` passes. Exact axiom reports
for the fresh-label construction, arbitrary-occurrence characterization, and
product theorem are in `.stellix/lean/B10SingleMark.log`; the characterization
inherits the finite G-table `native_decide` reflection axioms, while the
product theorem also depends on `Classical.choice` and `Quot.sound`. No
`sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` appears.

## Concrete one-hole boundary

The module now also packages the preserved F3 seed as a one-hole instance:
`b10_f3_seed_one_hole` proves its hole count is one, and
`b10_f3_seed_not_predecessor` derives its exclusion from B using the existing
exact `f3_no_g_table_descendant` proof. The new wrapper adds only
`[propext, Classical.choice, Quot.sound]`, inherited from the exact Foundation
certificate; no forbidden axioms occur. This anchors the one-hole language's
negative side but gives no infinite distinguishability result. The next
research step is to find a computable one-hole family with regular contexts
that separates infinitely many B states, or a finite recognizer that settles
the one-hole classification.

## Exact finite predecessor stages on the one-hole alphabet

The new offline replay `search/examples/b10_one_mark_preimages.rs` starts from
the fixed 26-state G algebra with one inert-hole state, computes exact
reflexive predecessor algebras, and minimizes each completed stage. Command:

```sh
nix develop .#search -c cargo run --offline --release \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b10_one_mark_preimages
```

Observed exact minima are 26 states for G₀, 57 for G₁, and 166 for G₂. The
unminimized G₁ and G₂ summary counts are 1,379 and 5,756, respectively. The
exact contextual backward-crossing counts are five at G₁ and five at G₂;
therefore G₂ is strictly contained in G₃. The replay also finds and validates a
concrete one-hole witness. Let `E = (S S) S`, `A = S (S S) S`, and
`Z = ((E E) E) H`. Then the 16-leaf term `((S S) A) Z` contracts at its root
to `(S Z) (A Z)`. The G₂ algebra rejects the source and accepts the target,
so the source is in G₃ minus G₂ and in B. The source has exactly one initial
hole. The example reconstructs the finite pure and single-hole state sets,
closes root-redex state pairs under pure application contexts, and asserts the
reported hole count, exact algebra verdicts, and one-step relation. A
breadth-first reduction replay from the target reaches G₀ acceptance in exactly
two steps, confirming membership in B by an explicit path. Neither direct nor
dominance-compressed G₃ materialization finished at the
20,000-summary cap; this is a precise incomplete computation, not a negative
verdict. Two pre-existing Rust warnings remain (`n` at `symbolic.rs:1779` and
unused `frontier_side` at
`symbolic.rs:2479`). The stage growth does not prove that the union B is
nonregular; regular languages can be increasing unions whose stages never
stabilize.

## F3 unary-wrapper context probe

The offline example `search/examples/b10_f3_unary_context_probe.rs` tests the
one-hole family `S^n(F3)` for `1 ≤ n ≤ 12`. For each term and each of the exact
G₀, G₁, and G₂ algebras, it computes the full state set of every pure one-hole
context by finite saturation: start at the candidate state and close under
application on either side by every pure-S-realizable state. This covers
arbitrary context depth, rather than a bounded list of trees. In all 36
stage/family cases the context state set is the singleton `{3}`, a rejecting
state; thus no pure context of these candidates is in G₀, G₁, or G₂.

The example also builds the reachable 227-state product of G₂ with the exact
23-state F3 recurrence algebra. The product language `F3 ∩ complement(G₂)`
passes the exact finite safety-invariant audit. For every tested n, unbounded
pure-context saturation reaches precisely product states `(3,3)`, `(3,16)`,
and `(3,20)`. The latter two lie in that inductive separator, so every pure
context reaching either state is permanently protected and outside B. The
single unresolved state `(3,3)` has a shortest context `((S S) S) [·]`.

The exact G₂ contextual step relation has accepting successors from source
state 3 (states 59, 70, 98, 134, 135), and the product relation has abstract
G₃ target pairs from `(3,3)`. For the shortest unresolved context
`((S S) S) [·]` at n=2, direct replay realizes a one-step return to product
component `(3,3)`, but no one-step G₂ target. Directly enumerating all 3,538
contexts with at most seven added S leaves that reach `(3,3)` found no
one-step G₂ target for any `n=1..12`. This finite search does not exclude
larger contexts or deeper entry into G; B classification remains open.

### Exact one-step context-summary frontier

The separate replay `search/examples/b10_f3_context_step_frontier.rs` refines
the context computation with a compositional summary containing (i) the
automaton state, (ii) the root S-spine information needed to detect a root
redex, and (iii) the set of automaton states reached by one contraction
anywhere in the term. Its composition rule lifts contractions in either child
and adds the root contraction when the left child has an `S S` spine. For each
reachable summary class, the executable directly enumerates all one-step
successors of its representative and asserts equality with the compositional
target set.

Offline replay completed with exact G₂ size 166 and 10,118 pure-term
summaries, and exact F3×G₂ product size 227 with 18,665 pure-term summaries.
The product language remains an inductive safety invariant. The G₂ summary of
`S^n(F3)` is a fixed point from n=1; its arbitrary pure-context closure has
174 summary classes and zero one-step targets accepted by G₂. The richer
F3×G₂ summary reaches its fixed point from n=2; its arbitrary pure-context
closure has 948 summary classes. Direct successor checks found that 774 of
those classes have at least one reduct outside the invariant, and the union of
all such target components is exactly `{(3,3)}`. This confirms the failure of
the proposed safety-invariant argument: unresolved reducts can return to the
same unresolved product component. It does not exhibit a path into G or prove
that any source belongs to B.

For the shortest unresolved context at n=2, the concrete successor check
realizes the `(3,3)` return: both one-step reducts and all four distinct
two-step terms have that product component. A breadth-first replay of all
rewrite positions through depth 64 checks the frontier sizes
`1 + d(d+1)/2` at each depth `d`; the 2,081 terms at depth 64 all still have
component `(3,3)`. No G₂-accepting term, product-invariant state, unprotected
template, or normal form appeared through that depth; the existing
`compositional_protection` certificate also accepted zero frontier terms.
For each of the 2,081 terms at depth 64, the exact direct one-step G₂ target
states matched `SymbolicAlgebra::one_step_states`, and none was accepted by
G₂. Together with the checks at all earlier layers, this gives a concrete
lower bound of more than 65 reductions before this witness can reach G₀.
The head-protection checker returned `Unknown` for both first reducts at a
64-step/100,000-leaf budget. These are bounded checks and do not establish
arbitrary-depth exclusion or membership in B. The published
strong-normalization decision procedure returns
`false` on the witness's pure-S erasure, so the existing exact closure routine
returns `ErasureDiverges` rather than a complete symbolic descendant set.
Nonnormalization of the erasure alone does not establish nonnormalization of
every symbolic path or exclude finite reachability to G.

A follow-up release replay increased the concrete breadth-first frontier bound
to 100. At each depth `d ≤ 100`, it asserted the exact size
`1 + d(d+1)/2`; the depth-100 frontier contains 5,051 distinct terms. Every
frontier term remains protected, has product component `(3,3)`, and is rejected
by G₂. For every term on every layer, direct enumeration of all rewrite
successors agrees with `SymbolicAlgebra::one_step_states`, and no immediate
successor is accepted by G₂. Thus this specific witness has no path to G₀ in
at most 101 reductions. The run was deliberately interrupted after completing
depth 100 because it had reached about 20 GB RSS while host memory was under
pressure; the source cap remains 128, but depths 101–128 were not computed.
No unbounded claim follows from this resource-limited replay.

Thus every pure context of `S^n(F3)` is excluded from G₃: the exact G₂ context
closure rejects its source and has no one-step G₂ target, uniformly for
n≥1. The known G₀/G₁/G₂ and new G₃ exclusions still do not classify
membership in the unbounded union B. Next derive a recursive grammar or
inductive invariant for the persistent reduction frontier at `(3,3)`, and
check whether it eventually reaches G₂ or admits a proof that it never does.
Keep the distinction between a repeated unresolved state and a path into G
explicit. Replay commands:

```sh
nix develop .#search -c cargo run --offline --release \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b10_f3_context_step_frontier
nix develop .#search -c cargo run --offline --release \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b10_f3_unary_context_probe
```

### G₁₈ predecessor search resource cutoff — 2026-12-08 UTC

Two experimental shared-DAG approaches attempted to classify immediate
predecessors of the five completed bounded G₁₇ context targets. The first
memoized G₂ reachability across candidate roots; its process disappeared
before printing candidate totals, with observed RSS up to about 21.6 GB. A
successor-based variant used the known 17-step target path to omit that branch
and tested alternate first successors for G₁₆ membership. It reproduced all
five G₁₇ targets, then was killed while processing the G₁₈ candidates; observed
RSS reached 38,461,868 KB, and the user-facing cgroup OOM-kill counter
increased from 4 to 5. Neither run classifies any G₁₈ candidate, and neither
supports a positive or negative G₁₈ result. The unbounded experimental code
was discarded. Do not rerun these broad screens; next seek an algebraic or
structural summary with an explicit low memory bound before attempting more
candidate checks.

## Rewrite invariance of the G-predecessor set — 2026-12-09 UTC

The B10 Lean module now proves the generic
`symbolic_predecessor_step_iff_of_forward_closed`: for any target predicate
forward-closed under finite rewrites, its predecessor set is invariant across
any single symbolic rewrite. Forward invariance uses confluence to join a
path from the source to the target predicate with the given rewrite, then
uses forward closure. Reverse invariance appends the rewrite to the
predecessor path. Its axiom report is `[propext, Classical.choice,
Quot.sound]`. Generic finite-path and common-reduct equivalences are proved as
`symbolic_predecessor_steps_iff_of_forward_closed` and
`symbolic_predecessor_joinable_iff_of_forward_closed`, with the same axiom
report. The B10 instance `b10_g_predecessor_step_iff` specializes the step
principle to G. Specializing the generic common-reduct equivalence gives
`b10_f3_joinable_not_predecessor`: if `t` and `f3Seed` have any common reduct,
then `t` is outside `Pre*(G)`. This excludes the seed's entire
rewrite-joinability class, not just its direct ancestor cone. Its axiom report
inherits the same G context-closure table reflection axioms as the B10
predecessor lemma. It is not a classification of all one-hole terms or a
regularity result.

The exact Lean check completed offline with one thread and `-M 8192` (8 GiB
Lean memory cap), under the shared `.stellix-lean.lock`. A prior process sample
was about 6.3 GiB RSS, not a measured peak; RSS was not sampled during the
latest generic-path check. The `.olean` was written, and the full axiom log
contains no `sorryAx`, `Lean.ofReduceBool`,
`trustCompiler`, or sorry declaration. The two new iff lemmas and the ancestor
exclusion inherit the existing context-closure table's `native_decide`
reflection axioms, as do the existing G-acceptance proofs; they add no new
finite table or trust mechanism. The module emitted one unused `Prod.fst`
simp-argument warning at line 387.

Replay from this worktree (serialized by the shared lock):

```sh
flock /home/sguzman/Code/Math/lemora/.workspace/.stellix-lean.lock \
  nix develop --offline .#search -c bash -lc 'root=/home/sguzman/Code/Math/wolfram-s/stellix-negative; dossier="$root/problems/wolfram-s-combinator"; out="$root/.stellix/lean"; fc="$root/.workspace/formal-conjectures"; export ELAN_HOME="$root/.workspace/elan"; export LEAN_PATH="$out:$(cd "$fc" && lake env printenv LEAN_PATH)"; toolchain=$(cat "$fc/lean-toolchain"); elan run "$toolchain" lean -M 8192 -j 1 --root="$dossier" -o "$out/B10SingleMark.olean" "$dossier/B10SingleMark.lean" 2>&1 | tee "$out/B10SingleMark.log"; test -f "$out/B10SingleMark.olean"; if rg -n "sorryAx|Lean.ofReduceBool|trustCompiler|declaration uses .sorry." "$out/B10SingleMark.log"; then exit 1; fi'
```

Next seek a bounded-memory structural characterization of the G₁₇ context
predecessors or a context-separation argument; do not repeat the broad G₁₈
screens above.

### Structural summary audit for the G₁₇ bottleneck — 2026-12-09 UTC

Source inspection of `search/examples/b10_f3_context_step_frontier.rs`
identifies the gap between the completed one-step summary and the unresolved
G₁₇ context check. Its `Summary` stores the current G₂ state, a bounded
root-S-spine descriptor, and a bitset of G₂ states reached by one contraction.
`combine` composes the bitset exactly across either child and adds a root
contraction when the left spine is saturated. This is sufficient to decide
whether a term or one immediate reduct lies in G₂, hence the next predecessor
stage from G₂. It discards the structural summaries of the reduct terms, so
those successor states cannot be recursively reused to decide depth 15.
The current G₁₇ context check instead enumerates exact term reducts.

Root contraction exposes why a single unindexed enrichment is inadequate:
the current `Head::S2` stores only the G₂ states of redex arguments `x` and
`y`, but computing the enriched summary of `((x z) (y z))` needs their
enriched signatures as well as that of `z`. A stage-indexed signature avoids
self-recursive types. Set `Σ₀` to the finite G₂ state set. For each fixed
`k`, let a `Σₖ₊₁` signature contain (i) the current `Σₖ` signature, (ii) a
root-spine descriptor `S0 | S1(x) | S2(x,y) | Other` with `x,y ∈ Σₖ`, and
(iii) the set of `Σₖ` signatures of all one-step reducts. Thus
`|Σₖ₊₁| ≤ |Σₖ| (2 + |Σₖ| + |Σₖ|²) 2^|Σₖ|`; every fixed-depth carrier is
finite, though this bound grows too quickly to imply tractability.

The bottom-up transition for `app(l,r)` uses the `Σₖ` transition on the
current child signatures. It maps each left successor signature `a` to
`appₖ(a,r)`, each right successor `b` to `appₖ(l,b)`, and, when the left
spine is `S2(x,y)`, adds the root-contraction signature
`appₖ(appₖ(x,r),appₖ(y,r))`. The new spine is `S1(r)` when the left spine is
`S0`, `S2(x,r)` when it is `S1(x)`, and `Other` otherwise. This specifies a
finite-depth candidate transition; its general correctness proof and useful
reachable-state bounds remain open. `Σₖ` is intended to decide `Gₖ₊₂`, so
G₁₇ requires level 15 above the 166-state G₂ algebra.

The transition has a direct inductive correctness argument: a one-step
reduction of `app(l,r)` is either a reduction inside `l`, inside `r`, or the
root redex. The stored successor signatures transform the first two cases
with the `Σₖ` application transition; `S2(x,y)` supplies exactly the arguments
needed for the root case. Conversely, every constructed successor comes
from one of those three constructors of `SymbolicStep`. A structural
induction therefore identifies the stored set with all direct reduct
signatures. Marking a `Σₖ₊₁` state accepting when its current `Σₖ` value or
one of its successor `Σₖ` values is accepting recognizes the next predecessor
stage. The following states the exact fixed-depth result and induction
obligations without implying a finite recognizer for the unbounded union.

### N-R136 — Exact finite automata for every fixed predecessor depth

Let `A₀` be the finite state algebra of the regular target `G₀`, and let
`G≤n` be the terms reaching `G₀` in at most `n` symbolic contractions.
Recursively construct finite carriers `Aₙ`. An `Aₙ₊₁` value stores its
current `Aₙ` value, a root-spine case `S0`, `S1(x)`, `S2(x,y)`, or `Other`
with `x,y∈Aₙ`, and the set of `Aₙ` values of all immediate reducts. For
`app(l,r)`, compute this last component by lifting each reduct of `l` through
the `Aₙ` application transition with the current value of `r`, lifting each
reduct of `r` symmetrically, and including the root contractum
`app(app(x,r),app(y,r))` exactly when `l` has spine `S2(x,y)`.

For every fixed `n`, the bottom-up evaluation `aₙ(t)` has two properties:

1. Its stored successor component is exactly `{aₙ(u) | t → u}`.
2. The recursive acceptance predicate recognizes exactly `G≤n`: at level
   zero it is the target algebra's acceptance; at the next level it accepts
   if the current lower-level value or one stored immediate-reduct value
   satisfies the preceding predicate.

For property 1, induct on term syntax at an application. Every one-step
contraction is inside the left child, inside the right child, or at the root.
The two lifted sets give the first cases. The root case exists exactly when
the left spine is `S2(x,y)`, whose contractum is `(x r)(y r)`. Conversely,
each inserted value is licensed by one of those three constructors of the
one-step relation. Property 2 follows by induction on `n`: a path of length
at most `n+1` either already has length at most `n`, or begins with one
direct reduct followed by a path of length at most `n`; property 1 makes
that test exact. Finiteness holds at every fixed level, with
`|Aₙ₊₁| ≤ |Aₙ|(2+|Aₙ|+|Aₙ|²)2^|Aₙ|`.

This gives an exact regular recognizer for each bounded predecessor stage,
not for `B=⋃ₙG≤n`: the carrier bound depends on `n`, and neither stabilization
nor a uniform finite carrier follows. The existing Rust `Σ₂` comparison on
4,707 bounded contexts corroborates the first nontrivial transition only;
the general result here is a paper proof, not Lean verification. The G₁₈
candidate scans remain closed at their previous memory failure. The next B10
step toward classifying the unbounded one-hole language still needs either a
context-distinguishability argument or a uniform finite recognizer; growth
of finite-stage minima alone is insufficient.

### Bounded level-2 signature probe

The Rust probe `--successor-profile-probe` implements the `Σ₂` transition from
the existing `Σ₁` summary and compares it with direct term summaries for every
pure-S context with at most seven added leaves around `S²(F3)`. All 4,707
contexts were distinct; every generated successor passed a separate recursive
one-step relation checker. For every context, the composed level-2 signature's
current summary, spine descriptor, and successor-summary set matched their
directly computed values. The bounded `Σ₂` signatures form 428 classes. The
old `Σ₁` summary had 84 classes on this family;
13 classes had conflicting `Σ₁` successor profiles, with 405 later contexts
differing from their class's first profile. This confirms that `Σ₁` alone cannot drive the next stage and
that the added `Σ₂` fields repair that failure on this bounded family. It
does not verify the general transition theorem or classify G₁₇. The run used
an explicit cap of 4,707 distinct contexts; it did not saturate closure under
all pure contexts.

Replay:

```sh
CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 nix develop --offline .#search -c \
  cargo run --offline --release --locked \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b10_f3_context_step_frontier -- --successor-profile-probe
```

The expanded run's peak RSS was not sampled. The first placement of the probe
after the unrelated product-summary closure was interrupted without a result;
the bounded probe was moved before that work. Next prove the stage-indexed
transition by induction and measure reachable `Σ₂` growth under an explicit
cap before extending to higher levels. Do not launch the G₁₇/G₁₈ breadth-first
fallback.

### Closure-probe scope correction — 2026-12-09 UTC

Static review found the initial `--level2-pure-closure-probe` implementation
only closed signatures from the pure leaf `S`. It was corrected to retain that
pure-S operand algebra separately and then close the level-two signature of
the actual seed `S²(F3)` under left and right application by each pure
signature. This is the right finite closure construction for all contexts
whose hole occurs once: their grammar is the seed, extended recursively by a
pure left or right sibling.

The corrected replay compiled and ran offline with one Cargo job, release
mode, and a 6 GiB virtual-address-space limit. It stopped at the pure-operand
state cap on three bounded attempts:

| State cap | Pure signatures reached | Seed-context signatures | Successor entries retained | Result |
|---:|---:|---:|---:|---|
| 128 | 128 | 0 | 110 | unknown: pure state cap |
| 512 | 512 | 0 | 538 | unknown: pure state cap |
| 768 | 768 | 0 | 832 | unknown: pure state cap |

The observed RSS samples were about 41 MiB, 321 MiB, and 282 MiB respectively;
these are samples, not measured peaks. All three processes ran under the 6 GiB
address-space ceiling. The finite pure-S `Σ₂` carrier therefore has at least
769 distinct signatures, assuming the paper-argued composition transition;
the seed-context closure was not reached, so this probe gives no classification
of `S²(F3)` contexts. No G₁₇/G₁₈ search was run.

A repeat of the same 768-state cap counted the component projections of the
reached pure signatures: 300 distinct current `Σ₁` summaries, 453 root-head
profiles, and 438 successor profiles; no signature had more than three
successors. These projections overlap and their counts do not add. The result
shows carrier growth comes from combinations of fields, rather than a single
successor set becoming large. It does not identify a valid smaller quotient
or prove that any field distinctions are irrelevant.

The obvious alternative of repeatedly calling the existing
`SymbolicAlgebra::preimage` is also memory-sensitive: its
`materialize_symbolic` helper stores a dense `Vec<Vec<usize>>` transition
matrix. At a 20,000-state cap, the indices alone can require
`20,000² × size_of::<usize>() = 3.2 GB` (about 2.98 GiB), before state,
hash-map, and allocator overhead. This is a source-level bound, not a measured
run. Avoid treating that cap as a low-memory minimization route.

Replay command (change the source cap to reproduce each row):

```sh
CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 nix develop --offline .#search -c \
  bash -c 'ulimit -Sv 6291456; exec cargo run --offline --release --locked \
    --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
    --example b10_f3_context_step_frontier -- --level2-pure-closure-probe'
```

The direct level-two summary composition compiled and was exercised by this
closure, but its general correctness remains a paper induction, not a Lean
theorem. Next derive a smaller transition-preserving quotient for pure
operands, or a proof that the distinctions in the large pure `Σ₂` carrier are
irrelevant to the seed-context stages. Do not simply raise the cap again or
launch the G₁₇/G₁₈ breadth-first fallback.

### Pure-only quotient pivot — 2026-12-09 UTC

A capped pure-stage quotient pilot built pure `Σ₁` summaries with a
signature-only work queue, retaining a parent-pair DAG instead of expanded
representative terms. At the 2,048-state cap it had a lower bound of 2,049
reachable raw pure summaries. All 2,048 retained summaries accepted `G₃`, and
their acceptance profiles agreed over identity plus 256 sampled one-level
left/right pure contexts (one profile class). The executable was sampled at
about 241 MiB RSS under the 6 GiB address-space limit; this is not a peak
measurement. The cap prevented construction of the minimized automaton.

Replay:

```sh
CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 nix develop --offline .#search -c \
  bash -c 'ulimit -Sv 6291456; exec cargo run --offline --release --locked \
    --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
    --example b10_f3_context_step_frontier -- --pure-g4-quotient-probe'
```

More decisively, the existing Lean theorem
`b10_g_pure_eval_accepting : ∀ t : Term, gAccept (eval 0 gOp t)` proves that
every pure S term lies in G. Since each finite predecessor stage contains G,
the pure-only restriction of every Gₖ is the universal pure language and has a
one-state accepting recognizer. Its large raw `Σ₁`/`Σ₂` signature carriers
therefore cannot explain or resolve the one-hole bottleneck. The theorem's
recorded axiom report includes the generated `native_decide` reflection axioms
for the 20-state pure table closure/acceptance, plus `propext` and
`Quot.sound`; no forbidden axiom marker is recorded.

The next quotient must preserve how pure siblings act on hole-bearing states.
It must also account for reducts with duplicated holes, so a quotient proved
only on pure terms is insufficient. Do not use this pure-only probe as evidence
for B regularity or for any G₁₇ context classification.

### On-demand signature closure and scaling limit

The generic `materialize_symbolic` helper retains a dense transition matrix
over its summary states. A carrier with 20,000 states would require
`20,000² * size_of::<usize>() = 3.2 GB` for transition indices alone. That is
a source-level bound for a full 20,000-state materialization, not a measured
allocation in the B10 runs.

The level-two probe already avoids that matrix: `probe_level2_pure_and_seed_context_closure`
uses `combine_level2` on demand and retains canonical signatures in a vector,
hash set, and work queue. The existing capped run stopped during pure-operand
closure at 768 states, before processing any seed-context state. It retained
832 successor entries; sampled RSS was about 282 MiB under a 6 GiB virtual
address-space ceiling (not a peak measurement). This is a completed level-two
implementation and bounded run, not a higher-level closure result.

For a generalized fixed-stage signature with encoded size `B`, let `P` be the
pure-operand closure and `C` the seed-context closure. On-demand saturation
visits at most `P(P+1)` pure combinations and `2PC` context extensions, while
retaining `O((P+C)B)` signature payload plus hash-index overhead. This avoids
the quadratic transition table over the reached carrier, but leaves
quadratic pure-closure time and does not bound `P`, `C`, or `B`. The existing
level-two implementation is a prototype of this storage strategy; extending
it to recursively indexed higher levels still needs implementation and proof.

For that extension, preserve exactness by (1) using each lower-stage
application transition with its inductive correctness proof, (2) interning
the complete canonical signature, including successor set and root-spine
data, (3) processing every newly exposed pair in both orders, and (4)
checking generated successors against the concrete one-step relation on small
representatives. Any bounded run must report `unknown` on a state or
signature-byte cap. This design and the existing level-two probe give no
G₁₇ classification.

### Bounded level-three context composition check

Added `Level3Summary` and its on-demand application transition to
`b10_f3_context_step_frontier.rs`. The signature stores the complete `Σ₂`
signature, the root-spine arguments at level two, and the set of `Σ₂`
signatures of one-step reducts. The root case composes the stored argument
signatures with the right operand, matching the same three-way split into
left-child, right-child, and root contractions used at level two.

The `--level3-context-probe` mode checked every pure one-hole context in the
existing family through seven added S leaves around `S²(F3)`: 4,707 distinct
contexts. For each, recursive composition matched the direct current
`Σ₂` signature, syntactic head descriptor, and the deduplicated `Σ₂`
signatures of all explicitly enumerated direct reducts; every enumerated edge
passed `is_one_step`. The probe found 911 distinct `Σ₃` signatures in this
bounded family and at most three distinct successor signatures per context.
This is bounded executable evidence for the `Σ₃` transition, not a proof for
all terms, a Lean theorem, or a G₁₇ classification. Peak RSS was not measured.

Reproduction (offline, one Cargo job, 1.5 GiB virtual-address-space ceiling,
single linker thread):

```sh
nix develop --offline .#search -c bash -c 'ulimit -Sv 1572864; export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0; cargo rustc --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b10_f3_context_step_frontier -- -C link-arg=-Wl,--threads=1 && exec ./problems/wolfram-s-combinator/search/target/release/examples/b10_f3_context_step_frontier --level3-context-probe'
```

The first capped link attempt with mold's default thread pool failed with
`Resource temporarily unavailable`; the recorded reproduction constrains
the linker to one thread. No claim about regularity follows.

### Bounded level-four context composition check

Added the recursively composed `Level4Summary`/`combine_level4` transition and
checked it over the same 4,707 distinct one-hole contexts. Each composed
signature matched the direct `Σ₃` summary, the syntactic root-spine
descriptor, and the deduplicated `Σ₃` signatures of every explicitly
enumerated direct reduct; all enumerated reducts passed the one-step assertion.
The bounded family yielded 1,410 distinct `Σ₄` signatures, with at most three
distinct successor signatures per context. This is an additional finite
composition check, not a general theorem or G₁₇ classification. Peak RSS was
not measured.

Reproduction uses the same offline, single-job, 1.5 GiB virtual-address-space
cap and one mold thread as the level-three command, with the mode changed to
`--level4-context-probe`:

```sh
nix develop --offline .#search -c bash -c 'ulimit -Sv 1572864; export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0; cargo rustc --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b10_f3_context_step_frontier -- -C link-arg=-Wl,--threads=1 && exec ./problems/wolfram-s-combinator/search/target/release/examples/b10_f3_context_step_frontier --level4-context-probe'
```

Next prove the indexed transition generically in Lean or extend one further
stage under the same cap. No regularity claim follows from these bounded
context checks.

### Lean startup constraint for the generic proof

A standalone, core-only Lean 4.33.1 proof draft was attempted so it would not
import Mathlib or `Foundation`. Both direct checks, with the process limited to
1.5 GiB virtual address space and with Lean's `-j 1` option on the second
attempt, terminated before parsing with `failed to create thread` (exit 134).
No theorem was checked and no axiom report was produced; the unverified draft
was removed. This is a Lean process-startup/resource failure, not mathematical
evidence. Do not raise the memory ceiling to work around it; continue with
bounded, capped Rust checks and retry Lean only when a lower-resource runtime
path is available.

Follow-up startup diagnostics also failed before Lean could print its version:
pinning the process to one allowed CPU and reducing its stack limit to 1 MiB
did not resolve `failed to create thread` under the same 1.5 GiB address-space
ceiling. No project file was parsed in these attempts.

### Bounded level-five context and stage screen

Added the recursively composed `Level5Summary` transition and ran it on all
4,707 distinct contexts in the same `C[S²(F3)]` family. Current `Σ₄`, head,
and explicit direct-reduct `Σ₄` signatures matched for each context, with
every concrete successor passing the one-step assertion. The family produced
1,847 distinct `Σ₅` signatures and at most three distinct successor
signatures per context.

The layered acceptance predicates found zero members in each of G₃, G₄, G₅,
G₆, and G₇ among these 4,707 terms; the run asserted their monotonicity. This
is a bounded negative result for this enumerated family only. It does not
exclude larger contexts, prove the general summary transition, or imply
regularity/nonregularity. The verifier's peak RSS was 327,628 KiB; the release
build peak was 255,852 KiB. Both ran under a 1.5 GiB virtual-address-space
limit. Peak measurements use GNU `time -v`.

Exact replay:

```sh
nix develop --offline .#search -c bash -c 'ulimit -Sv 1572864; export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0; /usr/bin/time -v cargo rustc --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b10_f3_context_step_frontier -- -C link-arg=-Wl,--threads=1 && /usr/bin/time -v ./problems/wolfram-s-combinator/search/target/release/examples/b10_f3_context_step_frontier --level5-context-probe'
```

Next seek a lower-resource Lean startup path for the general proof; if Lean
remains unavailable, continue only bounded signature checks with measured
RSS and preserve the fixed context bound.

### Generic stage-transition refactor

The repeated level-specific `combine_levelN` bodies are now wrappers around
one `StageSummary<S>`/`combine_stage` implementation parameterized by the
exact lower-stage application operation. The shared transition handles the
current state, root-spine descriptor, child reducts, and possible root
contraction uniformly. It is instantiated for levels two through five; this
is executable Rust generalization, not the missing Lean induction theorem.

After the refactor, the same bounded direct-successor screens reproduced the
prior outputs: level two had 84 base summary classes, 428 enriched classes,
13 base classes with conflicting successor profiles, and 405 conflict
observations; levels three, four, and five had 911, 1,410, and 1,847
signatures respectively. At each level the composed successor signatures
matched direct reduct summaries, and explicit reduct edges passed the
one-step assertion. The level-five acceptance counts remained zero in G₃
through G₇ for the 4,707 enumerated `C[S²(F3)]` contexts.

Measured peak RSS under the 1.5 GiB address-space cap was 256,296 KiB for the
generic refactor's release build, 327,836 KiB for its level-five probe,
327,448 KiB for level three, 327,432 KiB for level four, and 326,912 KiB for
the level-two successor-profile replay. The latter three reused the built
executable. These measurements establish the observed footprint for this
bounded family only; they do not bound higher-stage carriers or Lean.

### Higher-stage extension: compile-only status

Commit `25ecf1a` adds a level-six summary and macro-generated levels seven
through fifteen, together with a `--level15-context-probe` classifier for the
same 4,707 one-hole contexts. Static review found the probe was initially not
reachable from `main`; the dispatch is now present. No claim about G₁₇ follows
from the source alone, and the probe has not been run.

The source type-checks offline with this capped command (the 1 GiB virtual
address-space limit is set in the parent shell, before Nix starts):

```sh
ulimit -Sv 1048576
export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0
/usr/bin/time -v nix develop --offline .#search -c cargo check --offline --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b10_f3_context_step_frontier
```

The post-dispatch check passed with peak RSS 247,044 KiB. It is only a Rust
type-check, not an optimized build or a probe replay. It reported dead-code
warnings for generated stage head aliases and direct-head helpers, plus the
pre-existing library warnings. The probe's runtime and memory remain unknown;
any future run must retain an explicit hard resource cap and report `unknown`
if it reaches that cap. Lean verification and the generic stage-induction
proof remain outstanding.

#### Capped build attempts

Attempts to produce an executable for the probe all stopped before program
startup under the same 1 GiB address-space ceiling:

| Build profile | Outcome | Peak RSS |
| --- | --- | ---: |
| Release, thin LTO, one codegen unit | rustc/LLVM allocation failure, exit 101 | 563,260 KiB |
| Release, LTO disabled, 16 codegen units | rustc/LLVM allocation failure, exit 101 | 549,848 KiB |
| Debug, debug info disabled, 16 codegen units | mold could not mmap `/usr/lib/libmvec.so.1`, exit 101 | 247,588 KiB |

These are address-space cap failures, not probe classifications. The process
never reached `main`; all results are unknown. No larger cap was tried. Next
reduce compile/link memory or test an alternative linker under the same 1 GiB
ceiling. The peak RSS values are from GNU `time -v` on the complete Nix/Cargo
command.

#### Boxed-head runtime failure

Static layout analysis showed that `StageHead<S2>` stored two full lower-stage
summaries inline, making the nested summary type grow roughly threefold per
level. The S1/S2 payloads now use `Box<S>`. The unoptimized executable linked
with host GNU BFD under the same 1 GiB address-space cap. A run with the default
stack and a repeat with a 32 MiB stack both overflowed after about 65 seconds
(peak RSS 328,772 KiB and 326,780 KiB). This removes the immediate stack
failure only when the stack is large; it does not make the probe usable.

With boxed heads and the 32 MiB stack, the probe advanced farther but hit the
1 GiB address-space ceiling while allocating a 56-byte object. Peak RSS was
1,046,092 KiB after 1:18; the process aborted without printing any result. No
G₁₇ classification is available. This suggests that repeatedly cloning full
nested current/successor summaries, rather than only inline head storage, is
the remaining memory bottleneck. Next use shared immutable references for
nested summaries and rerun only after a capped type-check. Do not increase the
memory cap or enlarge the context family.

#### Shared summaries and runtime

To reduce deep-copy retention, `StageSummary.current` and its successor list
now hold `Arc` references, and S1/S2 head arguments share the same form. The
exact direct-successor comparison dereferences each Arc before equality. A
fresh offline `cargo check` passed at 248,224 KiB peak RSS under the same 1 GiB
address-space limit.

The G₁₇ probe no longer retains a `HashSet` of all full level-fifteen
signatures; it still checks each context's current, head, and direct-reduct
signatures and accumulates G₃..G₁₇ acceptance counts. It prints progress every
256 contexts. The debug+BFD run was stopped at 3:16, before the first progress
marker, at 326,412 KiB peak RSS. It produced no counts. The Arc representation
reduced retained memory, but the unoptimized level-fifteen transition remains
too slow for this family. Next use compact interned signatures or reduce
repeated lower-stage composition, then validate a small pilot with progress
and strict time/memory bounds before any full replay. No optimized build or
G₁₇ result is available.


### Compact interned level-fifteen implementation (unverified pilot)

To avoid repeatedly cloning nested level summaries, the source now includes a compact engine that interns each stage signature, represents heads and successors by IDs, memoizes pair applications, and memoizes acceptance. It declares explicit ceilings of 100,000 total signatures, 250,000 applications, and 500,000 successor entries. Both `--level15-context-pilot` (32 contexts) and `--level15-context-probe` (4,707 contexts) route to this engine.

The modified source passed an offline `cargo check` with one Cargo job and a 1 GiB virtual-address-space ceiling; measured peak RSS was 246,548 KiB. Before this compact rewrite, a 32-context pilot of the memoized nested representation passed its direct current/head/successor checks and monotone acceptance assertion in 4:00.89, with 640,600 KiB peak RSS. The compact pilot was later observed to have exited, but its terminal output and exit status were not recovered, so no compact-pilot result is accepted. No full-family compact probe result or G₁₇ classification exists. The interned transition remains an implementation hypothesis until its evidence is recovered and its generic correctness is established. Further execution is deferred after the owner reported a machine freeze; do not increase resource limits.


### Static indexing audit and remaining proof obligation

A read-only audit of the interned engine found the intended level mapping: the base `Summary` namespace is G₃; stage indices 0 through 13 represent the level-two through level-fifteen signatures; the acceptance memo indices 0 through 14 represent G₃ through G₁₇. Each stage has its own signature-ID namespace and pair-application memo. `apply_stage(k)` builds its current value, child successors, and possible S-root contraction using `apply_lower(k)`, which delegates to the base operation for k=0 and the immediately lower interned stage otherwise. This matches the shape of the generic `combine_stage` recurrence by inspection.

This audit does not prove the recurrence in Lean, prove the Rust implementation refines that recurrence, or validate the compact pilot. The hash-consing maps are intended to preserve structural equality by interning complete stage records; a formal proof still needs to establish that ID equality is equivalent to record equality at each stage and that memoized pair application is extensional. It must then prove by induction on templates that each produced ID denotes the corresponding nested `StageSummary`, and prove the acceptance recursion matches G₃ through G₁₇.

The engine’s caps count signatures, applications, and successor entries. They do not by themselves establish a measured peak-RSS or CPU-time envelope (in particular, allocator/hash-table overhead and construction of the algebra before the probe are outside those counters). Any future execution therefore needs an external hard resource/time limit and should be considered only after the owner-facing machine-freeze issue is addressed. No computation ran during this audit.


### Compact pilot termination under a tighter cap

One replay of the already-built `--level15-context-pilot` mode (32 contexts) was attempted without rebuilding or downloading dependencies. The process ran under `ulimit -Sv 786432`, `ulimit -t 30`, and a 32 MiB stack. It exited with status 137 before printing a progress marker or result. The process is now absent. The accessible cgroup memory-event file was unavailable and GNU time was not used, so the cause (and peak RSS) cannot be established from this run. No classification or G₁₇ evidence is accepted. Do not retry the same mode; any future attempt needs an execution path with independently enforced lower resource use and a way to capture termination diagnostics.


### F3 safety-certificate scope check

The existing `f3_core_closed`/`f3_core_steps` argument cannot be applied directly to arbitrary pure contexts around the F3 seed. `f3_core_steps` propagates core membership only along a `SymbolicSteps` path from a term already evaluated in `f3Core`; it gives no premise establishing `f3Core (eval (C[F3]))` for arbitrary context C. The previous exact F3×G₂ context closure for `n≥2` also leaves the pair `(3,3)` outside the proposed invariant, so it cannot discharge all-context exclusion. Therefore the seed-only theorem `f3_no_g_table_descendant` does not extend to `C[F3]` by this certificate alone. The remaining viable directions are an exact one-hole transition summary or a stronger context-entry invariant with a proof. This is static code inspection only.


### F3-state closure for every pure one-hole context

Using the 23×23 `f3Table` in `Foundation.lean`, the pure-term state set generated from the S state 0 is

```text
P = {0,2,3,5,6,7,8,9,10,11,12}.
```

Bottom-up evaluation of `f3Seed` gives state 16. Starting from 16 and repeatedly applying either `f3Op(c,p)` or `f3Op(p,c)` for `p ∈ P` reaches exactly

```text
C = {3,16,20}.
```

This is the exact abstract state set for contexts formed by putting one copy of `f3Seed` at a hole and surrounding it with arbitrary pure S terms: every context is built by repeatedly attaching a pure subtree on the left or right, and the two closure operations above are exact for those constructors. The checked-in `f3Core` mask 1,638,400 denotes `{16,19,20}`. Consequently, context classes 16 and 20 satisfy the F3 rewrite invariant; state 3 is the only class from C outside that invariant.

The finite closure was computed directly from the checked-in table with a fixed-point loop over all table states; no Nix, Lean, or Rust process was run. It is currently computational evidence, not a Lean theorem. A short generalization of `f3_no_g_table_descendant` should show that any term starting in `f3Core` has no G descendant, using `f3_core_steps`, `exclusion_project_f_eval`, `exclusion_project_eval`, and `exclusion_disjoint`. Formal closure proofs for P and C would then exclude all pure contexts in state 16 or 20 from B. Contexts in state 3 remain the only candidates; the earlier G₃ exclusion still leaves their higher-stage membership open.

#### Reproduction

Run from the repository root:

```sh
bash -c 'ulimit -v 131072; ulimit -t 5; exec python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py'
```

The run passed under the 128 MiB virtual-memory and five CPU-second limits with exact output:

```text
f3_table_shape=23x23
f3_seed_state=16
pure_states=[0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]
pure_context_states=[3, 16, 20]
f3_core_states=[16, 19, 20]
context_states_in_core=[16, 20]
context_states_outside_core=[3]
```

The script checks the table shape and literal syntax definitions before evaluating, and asserts the computed fixed points and closure conditions. This makes the finite calculation reproducible; the transition from these checks to a Lean proof remains outstanding.


### Lean formalization draft for the F3 context-state reduction

Added `B10F3ContextCore.lean`. It encodes the exact finite pure-state set and three-state context set; defines pure one-hole contexts; proves their closure by finite decision over `Fin 23`; generalizes the seed-only F3-core exclusion to any source term in the F3 core; and states that any G-predecessor witness for a pure context must start in F3 state 3. The source is a draft only.

A targeted check was attempted with:

```sh
bash -c 'ulimit -v 8388608; ulimit -t 300; export LEAN_NUM_THREADS=1; exec /usr/bin/time -v bash scripts/check-lean.sh B10F3ContextCore'
```

Lean exited before parsing with `failed to read file .../Mathlib/FieldTheory/IntermediateField/Basic.olean.private`. The file exists in the reused Lemora cache; its SHA-256 is `a833436bd3ff0d8284336c259afa247ebdcccc46d50f45e29f4acfb61261d901`, matching the copy in the other local Mathlib cache. GNU time measured 1,145,220 KiB peak RSS and 3.22 seconds elapsed. No `.olean` was emitted and no axiom report exists. The cause of the import read failure is unresolved; the cap was not raised and no network fetch was performed. Do not cite the module as Lean-verified.

### Cross-lane review of the B06 mixed callback

Protocol source: `coordination/COLLABORATION.md` from fetched main commit `92ab642777311c392f1d574e59b9ec6126c3446b`. Reviewed peer commit `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06` read-only. The constructive lane's `archiveMixedStack_callback_lo_exact` and first-zero queue/handoff theorems give exact strict-LO paths for mixed zero/positive stack callbacks. The induction preserves the original B seed through positive layers and resets to the inner stack at zero layers. These results do not prove return from B-growth to payload-counter mode or a repeatable update.

The F3 invariant is not applicable without a source F3-core premise. A concrete witness is the theorem's base case with `frameLevel = 0` and both level lists empty: source `archiveFrame 0 (B (archiveFrame 0))`, destination `archiveActive 0 (B (archiveFrame 0))`. Since B06 `Tpl` and Foundation `Template` share the S/application constructors, direct constructor-preserving embedding yields F3 state 3 at both ends. The extended `search/examples/f3_context_closure.py` replay confirmed `3 -> 3` under 128 MiB virtual memory and 5 CPU seconds. State 3 is outside F3 core `{16,19,20}`. This is exact table evidence for non-applicability, not a Lean theorem and not a G-acceptance classification. No peer code was modified and no search/compiler was run.

The G-acceptance part is already settled for this pair by `b10_g_pure_eval_accepting` in `B10SingleMark.lean`: erase the constructor names to the shared `Term` S/application syntax; both endpoint terms are pure and therefore G-accepted. Thus they cannot also be descendants of `f3Seed` under the proved F3 no-G theorem. This is a specific non-overlap result, not a statement that F3 classifies B06 states or constrains their later return boundary.

Mailbox: `coordination/exchange/negative.md`, result N-R001, review of the pinned constructive checkpoint, and open request N-Q001 for an exact candidate B-growth return-boundary witness or the precise missing return lemma.

### Exact F3 comparison of constructive boundary representatives

Reviewed constructive commit `353e963afdd2c982ff24e41e46f768ed4f22e5ef` read-only. Extended the existing low-cost F3 table replay with explicit ASTs for three exact B06 boundary pairs:

1. `archiveActive 1 (bIter 1 (archiveFrame 1))` to `archiveActive 1 (bIter 2 (archiveFrame 1))`, the C-R001 instance `i=1, m=0, levels=[]`.
2. `archiveActive 1 (archivePayload 1 1 (archiveTowerStack [0,0] (archiveFrame 1)))` to `archiveActive 1 (archiveTowerStack [0,0] (archiveFrame 1))`, the count-one first-zero re-entry instance `outerLevel=0, target=0, positivePrefix=[]`, `rest=[0]` (full stack `[0,0]`).
3. The C-R002 minimal mixed-stack source `archiveActive 1 (archivePayload 1 1 (archiveTowerStack [0] (archiveFrame 1)))` to `archiveActive 1 (bIter 2 (archiveFrame 1))`, with `target=0`, `levels=[]` (initial stack `[0]`).

Each pair evaluates to F3 state `(3,3)`. Each endpoint is also a closed pure S term, so `b10_g_pure_eval_accepting` proves its G acceptance. Therefore the currently available F3-state/G-acceptance observations do not distinguish these representatives. Exact `gOp` state values for these B06 terms were not computed. This does not prove reachability or non-reachability between the classes, and does not establish the same values for arbitrary parameters.

The table also gives `f3Op 16 0 = 3`, `f3Op 0 16 = 20`, and `f3Op 3 p = 3` for every pure reachable state `p`. Hence one right application of the leaf to the seed leaves the F3 core; subsequent right applications by pure terms preserve state 3. This identifies an infinite syntactic family outside the current core invariant, not a G-stage or predecessor-language classification.

Reproduction:

```sh
bash -c 'ulimit -v 131072; ulimit -t 5; python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py'
```

It passed under 128 MiB virtual memory and 5 CPU seconds. Outputs include the three `(3,3)` endpoint pairs and the one-step context equations above. No Lean or Rust search was run for this comparison.

The table replay now also checks the minimized G table and confirms the exact one-hole example `f3Seed S` has G state 3, which `gAccept` rejects. Both the F3 and G tables' state-3 rows are constant 3 under right application. Thus every further right extension of `f3Seed S` preserves abstract state 3 in both tables. This is a regular algebra summary for that restricted infinite context family; it does not show whether reductions from its members later reach G.

### Exact joint F3/G context closure

The same script now closes the checked-in 60-state `exclusionTable` over all pure S terms, then over every left/right pure application around `f3Seed`. The pure product closure has 37 states. The one-hole context closure has exactly three product states, projecting to

```text
(F3, G) = {(3,3), (16,3), (20,3)}.
```

Every projected G state is 3, which `gAccept` rejects. Thus the fixed G table rejects every pure one-hole context of `f3Seed`, at arbitrary context depth. The replay also checks the 60-state table projections agree with the F3/G operations for all 3,600 input pairs. This establishes direct non-membership in fixed G only; it does not rule out a future path into G from contexts with F3 state 3, and gives no classification of `Pre*(G)`.

The Lean draft `B10F3ContextCore.lean` now contains the structural proof idea for all pure one-hole contexts: the G table state 3 is absorbing under either left or right application, and `f3Seed` itself has G state 3. This proof has not been compiled or kernel checked. The low-cap retry failed before parsing/thread initialization as recorded above; no verified theorem claim is made.

### Coordinator duality results and the B06 marker-map boundary

Reviewed `research/duality/HANDOFF.md` and CHECKPOINT-02–05 at coordinator
commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, plus the constructive
mailbox at `454d87835fe7f5c7305b693802913ad9325a48a7`. These are complementary
paper results with bounded computational corroboration, not Lean-verified or
novelty-verified claims.

D02.5's segmented last-occurrence criterion is a potentially stronger
necessary screen than global subsequence and last-order checks. It applies to
a concrete S trace only after a sound inert-marker abstraction: the selected
markers must be opaque labels, and every concrete step must project to the
left-copy relation. The existing B10 `Template` origin projections and
protected-path lifting establish such facts for suitable hole-bearing
symbolic paths; no reviewed B06 theorem maps its active B-power/counter
subterms or generated history to these holes, or proves the needed trace
projection for those active/history subterms. The current B06 boundary
representatives are closed pure-S trees, so their marker word is empty. The
generic caller suffix can be labeled by inert holes along a certified macro,
but that does not establish differing marker segments between growth and
counter/re-entry. Hence D02.5 currently supplies no separation or return
obstruction for those B06 witnesses. Conversely, satisfying the word test
would only establish reachability in the relaxed word abstraction, not in S.

The finite pre-encoded selector tree and shared dispatcher are useful positive
baselines for finite choices but retain their explicitly stated gaps around
runtime-updated state/re-entry. The `(N,-P)` exact-cycle measure excludes a
literal finite-tree cycle; the B06 paths grow history and do not claim an
exact cycle, so that measure does not obstruct their progress. This review
used pinned source reads only: no code execution, Lean replay, or branch merge.
The exchange file records N-R005 and N-Q002.

The constructive lane replied at commit `b786d13de2b8ff573dfb1b8bb80bb6a84ce7573b`.
Its source review confirms that no current B06 theorem lifts the selected
strict-LO traces to marked templates; existing suffix lifting assumes the
active prefix already has a B06 grammar. This satisfies N-Q002's source-check
criterion: the missing hypothesis is a candidate-specific inert-hole map
whose holes remain opaque and whose symbolic steps project the whole LO trace.
This does not prove no such map can ever be devised. No computation or Lean
replay was needed.

Follow-up review of constructive tip `f4ebd78c9da54b9d7b06e02214025a83489474bf`
refines that conclusion. The exact increment theorem
`archiveActive_positive_BPower_stack_transition_lo_exact` and first-zero
re-entry theorem
`archiveActive_counter_one_towerStack_firstZero_atLevel_reentry_lo_exact`
both quantify over arbitrary caller suffixes. Instantiating each suffix with
`[hole 0, hole 1]` gives a sound inert-marker path: under the structural
identification of `A01.Tpl` and `Foundation.Template`, each `LOStep` projects
to `SymbolicStep` by induction. This cross-module map has not been Lean
formalized. Each macro's active terms and generated history are closed S-only,
so its source and destination marker words are both `01`; D02.5 applies with
empty inter-last-occurrence segment and cannot distinguish the endpoints.
The theorems still provide no path from a B-growth state to a counter/re-entry
state. This is a source-level paper transfer, not an obstruction or return
result. The mailbox records the refinement as N-R010 and asks the constructive
lane for any distinct-origin bridge witness.

The same ordered-copy criterion also does not strengthen the current F3
pure-one-hole context analysis: `b10_f3_seed_one_hole` proves `f3Seed` has
one inert label, and `F3PureOneHoleContext` adds only hole-free siblings.
Every source word is therefore the unary word `x`. Under D02.5, its sole
pre-last-occurrence segment is empty, while every descendant word is `x^n`
with `n≥1`; the segmented subsequence condition is automatic and leaves only
the already-known nondecreasing marker count. This is a source-level
deduction, not a new Lean declaration. Multi-origin templates may still have
nontrivial segment constraints, but no B06 candidate map has been established.

There is, however, a direct B10 transfer for arbitrary multi-origin
predecessor witnesses. By definition, `b10GPredecessor t` supplies a finite
`SymbolicSteps t u` path to a G-accepted template. `Template.hole i` is an
inert labeled leaf for this relation, so D02.5 applies without a B06
translation: the source and target `holeWord` have the same order of distinct
last occurrences, and every source segment between those occurrences embeds
as a subsequence of its corresponding target segment. This gives a
correlated condition on one accepted descendant, while the existing
`b10_g_predecessor_iff_all_origin_projections` theorem states separate
existential predecessor conditions for each origin. This imported theorem
does not add a yes/no membership criterion once that exact all-origin
equivalence is available: the equivalence already characterizes
`Pre*(G)`. It may help prune or structure candidate common witnesses, but
that practical value is untested. No concrete multi-origin B10 witness has
been excluded by it, and no regularity result follows. It is an imported
paper theorem, not a new Lean theorem. Any use on the one-hole F3 seed is
trivial by the unary argument above.

In fact, the word-only existence filter is vacuous for B10's fixed G target.
For any finite hole-label list `w`, there is a template `R(w)` with exactly
that hole word and accepted G state: take `R([])=S`, `R([i])=S (hole i)`,
`R([i,j])=(S (hole i)) (hole j)`, and for each later label set
`R(w ++ [j])=(S R(w)) (hole j)`. The G table gives `gOp 0 1=4` and
`gOp 4 1=1`; state 4 holds for the one-label case, state 1 for length at
least two, and both are accepted (the empty case has state 0, also accepted).
Thus every source hole word has an accepted target word-compatible by
reflexivity of the relaxed copy relation. This is only a word-compatible
target, not a reduction from the source. The construction is a source-level
induction over two literal table entries and the accept mask, not a Lean
declaration or an executed check. So D02.5 alone cannot exclude any B10
source from `Pre*(G)`; a useful argument would have to couple it with actual
term shape or path constraints.

### One-hole state-3 predecessor witness

The low-cap table script now constructs an explicit one-hole counterexample
to treating F3 state 3 as a no-predecessor class. Let `D=(S S)S`,
`Y=(D D)D`, and `T=((S S)Y)h`, with `h=Template.hole 0`. This is a root
redex with arguments `S`, `Y`, and `h`, so

```text
T = ((S S) Y) h  ->  (S h) (Y h).
```

The source and target both have F3 state 3; their G-table states are 3 and 1
respectively, and state 1 is G-accepted. The hole count is `1→2`, and the
source has 12 leaves. Hence this explicit symbolic one-step witness lies in
`b10GPredecessor` by its definition, despite the source's F3 state and direct
G rejection. The root contraction is the direct `SymbolicStep.root` instance;
the exact table replay checks the evaluations, and the existing
`g_high_level_correspondence` transfers G-table acceptance to the inherited
compositional language. This is not a new Lean declaration. The script
reproduces the term under 128 MiB and 5 CPU seconds.

This disproves any F3-state-only attempt to exclude all state-3 templates from
`Pre*(G)`. It does not show that a pure context of `f3Seed` with state 3 has an
accepted descendant; the specific context `f3Seed S` still has G state 3
after its first strict-LO step, and its later behavior is unresolved. The
script's 60-state abstract rewrite closure also reaches accepted states, but
that closure is only an over-approximation; the explicit `T` step, not the
abstract path, is the concrete evidence.

### State-(3,3) boundary suffix can be consumed — N-R146

The preceding 12-leaf witness places its hole in the third argument. A
separate exact-one-hole witness puts a literal trailing `S` in the third
argument and still reaches G in one root step. Let

```text
D = (S S) S
b = (((S D) S) D) h
T = S S b S
T -> (S S) (b S).
```

The checked-in joint `(F3,G)` tables evaluate `T` to `(3,3)` and its reduct to
`(3,1)`; G-state 1 is accepted. The sole hole remains exactly one in the
target. Thus `(F3,G)=(3,3)` does not certify that a final S argument is
inactive or that the one-hole term has no accepted successor. The witness is
not claimed reachable from `f3Seed S`; that seed-context frontier remains a
separate syntax-sensitive question.

The reproducible checker computes the exact joint-state closures for closed
trees and exactly-one-hole trees using
`C ::= S | C C` and `H ::= h | H C | C H`. It obtains 37 closed states and 21
exactly-one-hole states. Scanning their operand-state pairs for redexes
`S a b S -> (a S) (b S)` finds 53 state-pair combinations with source state
`(3,3)` and accepted target. The minimum source among these combinations has
12 total leaves, including one hole; the script prints one of the three
minimum representative pairs.
The dynamic program retains minimum-leaf representatives because both source
and target evaluation depend only on the joint child states, so it exactly
minimizes within this redex family.

Replay under the established cap:

```sh
ulimit -v 131072; ulimit -t 5
python3 problems/wolfram-s-combinator/search/examples/b10_boundary_suffix_acceptor.py
```

This is exact finite-table evidence, not Lean verification, a regularity
result, or an exclusion/connection result for the `f3Seed S` reachable set.
It narrows the invariant needed there: the product state must be combined
with syntax that records the outer spine and its pending suffix boundary.

### Boundary-accepting profiles are absent through the complete distance-12 source family — N-R147

Every descendant of `f3Seed S` has at least one hole: a native S contraction
preserves the occurrences in its first two redex arguments and copies the
third, so hole count cannot decrease. The checker therefore uses the wider
grammar `H+ ::= h | H+ C | C H+ | H+ H+` to cover descendants with any positive
hole count, not just the exactly-one-hole initial domain. Its exact joint
`(F3,G)` closure has 23 states (the closed-tree closure has 37).

For root boundary sources `S a b S` with at least one hole, whole-source state
`(3,3)`, and G-accepted contractum, the finite closure gives 64 operand-state
pairs and 31 distinct local G argument profiles. The checked-in capped
`f3_context_closure.py` output has 16 redex profiles in its BFS set (complete
through distance 10 plus 108 discovered distance-11 terms), 15 in the complete
distance-11 source family, and 15 in the complete distance-12 source family
(11,370 path instances). None of the 31 boundary-accepting profiles occurs in
their union; in particular, the shortest witness's `(0,25,0)` profile is
absent. `b10_boundary_suffix_acceptor.py` asserts this empty intersection
against the profile sets emitted by the frontier checker. Both were run under
128 MiB / five CPU seconds; no frontier depth was increased.

Thus no term in the complete source families through 12 contractions has a
local profile that could produce an accepted root step of the specific form
`S a b S → (a S)(b S)` with source state `(3,3)`. This does not cover sources
at distance 13 or prove the profile gap inductively. N-R149 below generalizes
the root shape; contextual events remain open. The earlier locally accepting
profiles `(0,0,1)` and `(0,0,4)` remain present and shielded. This is a bounded
syntax-sensitive gap, not an unbounded `Pre*(G)` result. Next lift the root
profile constraints to the exact event/context action without enlarging the
frontier.

### General root-event profiles are also absent through distance 12 — N-R149

The preceding root-boundary calculation fixed the third argument to literal
`S`. The same joint-table closure now ranges over every root redex
`S a b c → (a c)(b c)`, with `a,b,c` drawn independently from closed terms or
terms containing at least one hole, and with at least one hole among the three
arguments. This covers every root-redex source in the descendant domain; the
third argument may be an arbitrary term.

Among 4,543 joint-state triples `(state(a), state(b), state(c))`, 787 distinct
G-state argument profiles give whole-source state `(F3,G)=(3,3)` and a
G-accepted contractum. None overlaps the union of the capped BFS profiles and
the complete source-profile sets at distances 11 and 12. Because those sets
record the argument profile of every redex, no term in the complete source
families through 12 contractions has an accepted **root** redex from state
`(3,3)`, for any third argument. The exact audit asserts the counts and empty
intersection and runs under 128 MiB / five CPU seconds. This remains exact
finite-table evidence, not Lean verification.

This strengthens N-R147's bounded root-event result and supersedes its
literal-third-argument restriction. It does not exclude an accepted redex
strictly inside a surrounding context, where the outer G-context map changes
the observed target state. Nor does it cover distance 13 onward or give an
inductive invariant. Continue by lifting these root-profile constraints to
the exact event/context action, without repeating the failed fixed-radius
summary scans.

### Minimum one-hole witness for the generalized root-event abstraction — N-R150

The joint-state closure also retains one minimum-leaf representative per
exactly-one-hole state and per closed state. Across 3,432 representative
argument combinations, placing the one-hole term in each possible slot,
whose root redex `S a b c` has source state `(3,3)` and G-accepted contractum,
the minimum source has 11 leaves; three retained combinations attain that
minimum. One witness is

```text
(((S ((S ((S S) S)) S)) (S h)) ((S S) S))
  -> ((((S ((S S) S)) S) ((S S) S)) ((S h) ((S S) S)))
```

Its argument G-profile is `(15,4,5)`, its source has one hole and joint state
`(3,3)`, and its target has one hole, 13 leaves, and joint state `(3,25)`;
G-state 25 is accepted. The seed context `f3Seed S` also has 13 leaves. The
source itself cannot be a descendant of that seed because it is smaller and
leaf count never decreases. But the target size gives no leaf-count exclusion,
and this source could occur as a subterm of a larger context. It therefore
does not supply a reachability witness or a useful size invariant; it is an
exact concrete witness to the over-approximation gap behind N-R149. The
minimum is exact for the retained table-state representatives, not a census
of all syntactic minimizers. The low-cap checker asserts the displayed source
and target states, hole counts, and sizes; no Lean verification is claimed.

### The 13-leaf accepted witness is not reachable from `f3Seed S` — N-R151

Write `T` for the 13-leaf accepted target above and `I = f3Seed S`, also with
13 leaves and one hole. Leaf count is nondecreasing under every native S step,
with increment `leaves(c)-1` when the redex's third argument is `c`. Hole
count is also nondecreasing, with increment `holes(c)`. Thus any path from
`I` to `T` must preserve both counts at every step; every redex on such a path
must have third argument the single leaf `S` (the other one-leaf possibility,
the hole, would increase hole count).

A final size-preserving step can only contract a subterm of RHS form
`(x S)(y S)`, whose unique size-preserving predecessor is `S x y S`. An exact
recursive scan of `T` finds one such site, at address `L`; its predecessor is

```text
P = ((((S (S ((S S) S))) (S S)) S) ((S h) ((S S) S))).
```

The native step at `L` maps `P` to `T`. A recursive scan of `P` finds no
subterm of RHS form `(x S)(y S)`, so `P` has no predecessor that could be the
previous state of a path from `I` preserving leaf and hole counts. Also
`P ≠ I`. Therefore no unrestricted native-S path from `f3Seed S` reaches this
specific accepted `T`: a zero-step path fails by inequality, a one-step path
would require predecessor `I`, and a longer path would require an admissible
predecessor of `P`.

This is an exact structural exclusion for one accepted 13-leaf term, not a
classification of `Pre*(G)` or all state-(3,3) root events. The checker
verifies the unique site, exact inverse and forward terms, the absence of a
second inverse site in `P`, and both endpoint counts under 128 MiB / five CPU
seconds. It is not Lean-verified.

Replay sequentially under the same cap:

```sh
ulimit -v 131072; ulimit -t 5
python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py
python3 problems/wolfram-s-combinator/search/examples/b10_boundary_suffix_acceptor.py
```

### Bounded reduct frontier for the specific context `f3Seed S`

The latest capped script extends the analysis from its first LO step to two
source-specific reduction checks. First, it enumerates every contextual
redex successor from `f3Seed S` breadth-first. With an 800-unique-term cap,
256-leaf cap, 128 MiB virtual-memory limit and five CPU seconds, it discovers
all 692 terms at rewrite distances 0 through 10, with no G-accepted term.
Every one of the 800 distinct discovered terms has exact product table state
`(F3,G)=(3,3)`. It then reaches the state cap while processing distance 10,
having discovered 108 terms at distance 11; no leaf cap fires and the largest
discovered tree has 218 leaves. This is complete through distance 10 only,
not an exclusion from `Pre*(G)`.

The replay also inspects every redex in all 297 terms at distances 0 through 9,
covering 1,338 one-step contractions. Their S-argument tuples produce 16
distinct 60-state profiles; none is the N-R009 accepting-root profile
`(0,31,1)`. The local redex state pairs are only `(3,3)`, `(53,53)`,
`(55,59)`, and `(56,56)`, projecting respectively to
`(3,3)→(3,3)`, `(16,3)→(16,3)`, `(18,1)→(22,1)`, and `(19,3)→(19,3)`.
Thus some local subterms can already have accepted G states while the whole
term remains rejected by its outer context. The missing accepting-root
profile is a candidate syntax-sensitive distinction; this bounded set has
not been proved closed under arbitrary rewrites.

Second, it follows the exact deterministic strict-LO orbit for 73
contractions, stopping when the next term crosses the 10,000-leaf guard. The
last term has 10,340 leaves and 958 hole occurrences. Every one of the 74
observed terms has product table state `(F3,G)=(3,3)` and is G-rejected. The
orbit is not proved to normalize or retain this state indefinitely. This
concrete syntax-sensitive frontier explains why the 60-state abstract
rewrite closure's accepted descendants do not themselves give a path from
`f3Seed S`. In particular, the separate 12-leaf state-3 witness has an
accepted root reduct with a profile absent from all inspected redexes, whereas
all terms through distance 10 from `f3Seed S` remain at `(3,3)`. A finite
signature preserving this local frontier remains open.

### Exact distance-12 continuation — 2026-12-11 UTC

The distance-10 layer is complete: all 395 source terms were processed,
giving 2,072 one-step contractions. A context-fold through the finite
60-state exclusion algebra showed every distance-11 target is `(F3,G)=(3,3)`.
The fold was checked against direct whole-term evaluation on all 1,338
materialized transitions from source distances 0–9.

To cover one more step without storing successor trees, the script uses an
exact recursive one-step summary `(state, head, targets)`. `head` records
whether the term is `S`, `S x`, `S x y`, or another left-spine shape, with the
abstract argument states when needed. `targets` is the set of product states
of every one-redex reduct. At an application, child targets are mapped through
the operation table; if the left child has head `S x y`, the root target
`(x z)(y z)` is added. These are exactly the three cases for a contextual
one-step contraction (left child, right child, or root). The recurrence
matched direct successor enumeration for all 800 terms in the capped graph.

Applied to each of the 2,072 generated distance-11 terms, the summary returned
only target state `(3,3)`; no G-accepted target occurred. The direct local
redex profile annotation also matched explicit redex extraction for all 2,072
terms. Together with the complete radius-10 ball, this gives bounded
arbitrary-rewrite rejection through distance 12 for `f3Seed S`. Reproduction
uses the same command and caps below. This is exact finite table evidence,
not a Lean-checked summary theorem, an unbounded `Pre*(G)` result, or a claim
about other pure contexts.

Replay under fixed limits:

```sh
bash -c 'ulimit -v 131072; ulimit -t 5; exec python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py'
```

The output reports the BFS depth histogram, cap reason, local redex profiles,
strict-LO step count, product-state set and final leaf/hole counts. This is
bounded corroboration, not Lean verification or an unbounded predecessor
result.

### Exact distance-13 continuation — 2026-12-11 UTC

The complete BFS source ball through distance 10 is unchanged (692 terms;
the 800-term cap stops after discovering 108 distance-11 terms). The exact
distance-10 layer has 395 terms and all 2,072 outgoing contractions were
processed. To reach distance 13 without storing larger levels, the replay
streamed two further concrete contractions from that layer and applied the
recursive exact one-step summary to each resulting distance-12 term. It
processed 11,370 such terms with path multiplicity, below the separate
30,000-summary cap. The source terms and every one-step target in this
extension had product state `(F3,G)=(3,3)`; no accepted target occurred. The
extension completed under 128 MiB virtual memory and 5 CPU seconds (reported
wall time 1.49 seconds).

Completeness is by shortest-path prefixes: any term at minimum distance 13
has a distance-10 prefix in the fully enumerated ball, then appears among the
two streamed successor layers, and its final one-step reduct states are
included by the summary. Distances at most 12 are covered by the prior exact
frontier. The summary recurrence's direct target sets had previously matched
explicit successor enumeration on all 800 terms in the capped graph. This
was supplemented by direct target-set enumeration on 128 of the 11,370
distance-12 terms; all 128 matched exactly. This remains exact finite table
computation plus a structural recurrence, not a Lean-checked theorem or an
unbounded `Pre*(G)` exclusion. The bounded absence of a proper normal
G-state-3 subterm recorded in N-R014 is also only a candidate-profile
rejection, not a closure proof.

The same stream aggregated every local G-table redex-argument triple in its
11,370 distance-12 source terms, with path multiplicity. It found exactly
the same 15-profile set as the preceding 2,072-term generated successor
family from distance 10; neither family is deduplicated by minimum distance.
The accepting counterexample profile `(0,31,1)` is absent. On 128 distance-12 samples, both the recursive profile
annotation and the one-step target mask matched explicit redex/successor
enumeration. This finite layer-to-layer stabilization is a useful candidate
signature, but no rewrite-closed transition theorem for the profile set has
been established.

Enumerating all 26³ G-state triples shows that two profiles in this observed
set, `(0,0,1)` and `(0,0,4)`, contract locally to accepted G-state 1. Both
profiles occur in each generated frontier. Nevertheless the exact whole-term
one-step target summary remains `(3,3)` throughout the distance-12 source
family. Thus profile-set membership without the surrounding context action
cannot serve as the exclusion invariant. A finite shield/context-map summary
is the next candidate; no such summary has yet been proved closed.

### Context-shield refinement and internal counterexample — 2026-12-11 UTC

The recursive annotation now records, for each redex, whether any sibling on
its path to the current term root has G-state 3. Across all 11,370 streamed
distance-12 source terms, no locally G-accepting redex was unshielded at the
whole-term root. Direct checks on 129 source terms matched this annotation;
the 92 locally accepting redex occurrences in those samples were masked by
two constant context maps, one for each profile `(0,0,1)` and `(0,0,4)`. Each
map sends all 26 possible local G-states to 3. This explains the rejected
whole-term targets in those samples.

A stronger recursive condition fails. In the first failing 146-leaf source,
the G-state-3 subterm at path `L^6` contains a redex at its own path `L` with
profile `(0,0,4)`. That redex's local G-state is `1 -> 1`, and it has no
G-state-3 sibling within the subterm; a sibling outside that subterm has
state 3 and makes the full context map constant 3. Thus “every G3 subterm is
internally safe” is false even though the full root remains protected. The
exact path, profile, local states, and replayed source term are emitted by the
bounded script.

This points to context maps relative to the whole active term, not hereditary
safety of every G3 subterm. It is still a bounded observation: no transition
closure theorem for the context-map family has been proved, and no unbounded
predecessor exclusion follows. The augmented replay exited 0 under the same
128 MiB/five CPU-second limits (about 3.2 seconds wall time in the latest run).

As a one-step stability probe, the replay then generated distance-13 terms
from the first 64 streamed distance-12 sources, stopping after 256 target
terms. The recursive shield annotation matched direct redex-address checks
for all 256; none contained an unshielded locally accepting profile, and no
accepted whole-term target was found. This is a sample of the next layer, not
a complete transition-closure check. It keeps the root-shield candidate live
while the counterexample above rules out its hereditary subterm version.

Reproduction:

```sh
bash -c 'ulimit -v 131072; ulimit -t 5; python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py'
```

The same replay also constructs a compositional context-outcome annotation:
for each redex it records the local G argument profile and the G state reached
at the whole-term root after contraction. At applications, child outcomes are
lifted through the opposite sibling using the exact G operation table; an
exposed saturated left prefix contributes its root-redex event. On 128 of the
sampled distance-13 targets, these recursive annotations matched an independent
calculation from explicit redex addresses and unary context maps. Every
recorded whole-term target state was 3, and none was G-accepted. This validates
the annotation on that sample; it does not prove that the signature is closed
under rewriting. The replay remained under 128 MiB and five CPU seconds.

### Review of the coordinator's combinator-duality handoff

At coordinator commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, the negative
lane's targeted question asks whether D02.5 can be soundly applied to a concrete
B06 return/re-entry candidate. The answer remains conditional and
nonseparating: the B06 macro theorems accept arbitrary caller suffixes, so two
inert marker holes can be appended and preserved along each certified macro.
But both ends of each macro then have marker word `01`, with no letters between
the distinguished last occurrences. D02.5 accepts these pairs and distinguishes
neither the B-power increment nor the first-zero re-entry. There is no
established map from active B06 history or an intermediate strict-LO return
trace to opaque origins; assigning markers to those active closed S subterms
would not preserve the theorem's hypotheses.

The finite pre-encoded selector and common dispatcher are useful comparison
grammars, but they do not provide a B06 adapter: the selected decision tree
strictly shrinks, while the dispatcher's bit is supplied in its initial input.
The exact-cycle measure is compatible with B06's growing-history path. The
handoff therefore supplies architectural constraints and a possible future
test case, not a new obstruction or a result on the active B06 bridge. This is
a pinned source review only; no proof replay, computation, or branch integration
was performed. See mailbox entry N-R022 for the precise missing-map request.

### Three-step continuation of the hereditary-shield witness

The exact 146-leaf descendant from N-R018 refutes the claim that each G-state-3
subterm is internally shielded. As a local follow-up, the capped replay
enumerated all arbitrary contextual contractions from this one term through
depth three. It processed 6 first-step, 36 second-step, and 216 third-step
edges; every reached term at depths 1–3 had G-state 3, and no accepted G-state
was found. This source is reachable in 12 contractions from the complete
distance-10 frontier used in N-R015, so the check extends one witnessed branch
to path length 15; it does not add a complete distance-14/15 frontier.

The replay completed in 3.04 seconds under the existing 128 MiB and five CPU
second ceilings. This neighborhood is complete only from the single selected
146-leaf term, with path multiplicity; no result about its other ancestors or
all distance-13 states follows. The counterexample to hereditary shielding
therefore remains, and the whole-root closure question remains open. See
N-R023 in the mailbox.

### Exact all-term recurrence for one-step context outcomes

For any finite template `t`, let `G(t)` be its bottom-up G-table state, and
define `R(t)` to contain `(p,q)` whenever some redex in `t` has local G
argument profile `p` and its contraction gives whole-term G state `q`. The
recursive annotation in `f3_context_closure.py` computes this relation exactly:

```text
R(S) = R(hole) = ∅
R(l r) = { (p, gOp(q, G(r))) : (p,q) ∈ R(l) }
       ∪ { (p, gOp(G(l), q)) : (p,q) ∈ R(r) }
       ∪ { ((G(x),G(y),G(r)), gOp(gOp(G(x),G(r)),gOp(G(y),G(r)))) }
```

The last set is included only when the exposed left spine of `l` is `S x y`;
it describes the root contraction. Structural induction proves exactness:
every redex of an application is in its left child, right child, or at its
root, and G evaluation transports each child contractum through the sibling by
one table operation. Conversely every event in the recurrence comes from one
of those concrete redex positions. Thus this summary is exact for every finite
term, not merely the sampled frontier.

This all-term recurrence sharpens what N-R021's 128 explicit address checks
were corroborating. It still does not make `R(t)` a transition-closed abstract
state: the recurrence for a successor may depend on syntax and redex positions
that `R(t)` forgets. Establishing a finite closed quotient for descendants of
`f3Seed S`, or finding an accepted descendant, remains the B10 problem. This is
a paper induction; the Lean draft has not been compiled.

### Counterexample: exact one-step signature does not determine `Pre*(G)`

The one-step event relation is exact but forgets redex positions and residual
syntax. A bounded census found two one-hole templates with the same event
signature and different predecessor-language membership. Put

```text
D = S ((S S) S)
Q = ((S S) S) D
A = h Q
B = (Q S) h
```

Both `A` and `B` have G-state 3, the same implementation head descriptor
`(3,)`, and the same single event `((0,0,7),3)`: their unique source redex is
the root of `Q`, with the same local argument profile and whole-context target
state.

For `A`, that redex is at address `R` and contracts as
`h Q → h ((S D)(S D))`. The result is a normal form (its only S-headed spine
subterms have fewer than three arguments) and remains G-rejected. Thus no
finite reduct of `A` is in G. For `B`, the same `Q` redex is at `LL`:

```text
(Q S) h → (((S D)(S D)) S) h → ((D S)((S D) S)) h.
```

The second contraction is at `L`; the final term has G-state 25, which is
accepted. Therefore `A ∉ Pre*(G)` while `B ∈ Pre*(G)`, despite identical
`(G-state, head descriptor, R(t))` signatures. This refutes that signature as
a sufficient classifier on the full one-hole template domain. It does not
refute a refinement that retains redex addresses/residual syntax, or a
signature specialized to the pure contexts around `f3Seed`.

The independent probe enumerated pure and one-hole terms by increasing leaf
count and stopped at this 9-leaf counterexample, after examining 16,132 terms.
It checked the source event sets and one-step successors against explicit
redex-address enumeration and context-map evaluation; the two-step accepted
endpoint evaluates to 25. The run stayed within 128 MiB and five CPU seconds.
See N-R025. This is exact bounded table evidence plus a direct finite argument,
not a Lean proof or a global statement about all possible refined signatures.

### Infinite wrapper family preserves the membership/signature split

The N-R025 counterexample pumps to every depth of right-nested left-S
wrapping. Let `W₀(t)=t`, `Wₖ₊₁(t)=S Wₖ(t)`, and keep its terms
`A=h Q`, `B=(Q S)h`. For every `k≥0`,

```text
(G-state, head descriptor, R)(Wₖ(A))
  = (G-state, head descriptor, R)(Wₖ(B)),
Wₖ(A) ∉ Pre*(G),   Wₖ(B) ∈ Pre*(G).
```

For the signature equality, wrapping has no new root redex and lifts every
inner redex. It keeps the local redex profile and maps its whole-term target
state `q` to `f(q)=gOp(0,q)`. The base pair has the same singleton event
`{((0,0,7),3)}`, and `f(3)=3`; both wrapped terms also have G-state 3. Their
head descriptors are equal: `(3,)` at depth zero, then `(1,3)` at every
positive depth because the wrapper's left child is the leaf S. Thus the exact
event signature remains equal at all depths.

For membership, every reduction from A is forced to its G-rejected normal
form of state 3; left-S wrappers are under-applied and cannot add redexes, and
`f(3)=3`, so every wrapped normal form remains rejected. B's known two-step
path reaches a G-accepted state 25. Its lifted path reaches the corresponding
wrapped endpoint, whose state is `f(25)=4` at depth one and remains 4 because
`f(4)=4`; both states 25 and 4 satisfy the checked-in `gAccept` bit mask.

This is a paper proof from N-R025's exact base paths and the literal `gTable`
row / `gAccept` mask in `Foundation.lean`; no new search or proof replay was
run. It strengthens the finite N-R025 counterexample to an infinite family
for this exact signature. It does not show that `Pre*(G)` is nonregular, and
other finite or syntax-sensitive signatures may separate the family.

#### The immediate successor refinement separates this family

Let `σ(t)=(G-state, head descriptor, R(t))` be N-R025's signature and define
`Q(t)=(σ(t), {σ(u) | t → u})`. The family above is not a collision for Q.
Each wrapped A has exactly one direct reduct, a wrapped normal form with empty
event set. Each wrapped B has exactly one direct reduct, whose event set is
nonempty because the second contraction in N-R025 is available. Under further
left-S wrapping, the event target map changes values but never removes an
event. Therefore the singleton sets of successor-`σ` values differ at every
wrapper depth. This is a structural consequence of the exact N-R025
redexes, not a new replay; it only shows that this particular family is
separated by this one refinement. It gives no bound on the profile depth
needed for other pairs.

### Product-state collision and full-context-map refinement

The two templates above also both evaluate to F3 state 3, G state 3, and
exclusion-table state 3. Their unique first successors remain at those same
three table states. So the existing 60-state product abstraction also fails
to distinguish this nonmember of `Pre*(G)` from the member, even when the
one-step event signature is available.

Their full unary G-context maps at the unique source redex do differ. The map
for `A` is constant 3. The map for `B` sends input states 0, 2, and 5 to 1;
states 19 and 25 to 25; and every other state to 3. Both send the actual local
contractum state 9 to root state 3, which is why the N-R025 event set loses
this distinction. Full context maps are therefore a meaningful refinement
candidate, though this single pair does not prove they suffice.

The probe also exhausted all closed and exactly-one-hole templates through
nine leaves: 19,633 terms total, of which 10,177 have G-state 3 and at least
one redex. Their 4,452 distinct signatures of `(G state, head descriptor,
local profile/full context-map set)` had no collision between a two-step
G-accepted descendant and no such descendant. The census stayed within 128
MiB and five CPU seconds. This is only a finite-depth test of a bounded
reachability horizon; full-map signature closure and `Pre*(G)` classification
remain open. See N-R026.

The constructive lane's latest result C-R016, reviewed at commit
`f0fa37252b9e3678f84d2ad6954bd3d53bc4bc9d`, proves that reframing a tower-stack
head as a payload over the tail adds exactly 44 leaves with the same caller
suffix. This means the target is compatible with the native leaf monotonicity
invariant; it is not evidence of a path or re-entry. It does not supply a map
from B06 configurations to this B10 context family. See N-R027.

### B10 Lean draft retry

One targeted retry of `bash scripts/check-lean.sh B10F3ContextCore` used the existing cache, `LEAN_NUM_THREADS=1`, a 1.5 GiB virtual-address-space limit, and a 60 CPU-second limit. Nix identified the local dirty worktree; Lean then exited 134 with `libc++abi: terminating due to uncaught exception of type lean::exception: failed to create thread`. The prior checker log still records the earlier pre-parse `.olean.private` read failure, so this retry produced no parse, elaboration, `.olean`, or axiom evidence. Afterward no Lean/Lake/Nix/Cargo process remained; `free -h` reported 38 GiB available at that observation. `ulimit -a` showed an 8 MiB stack limit, user process ceiling 253,138, and five visible process/thread entries; the accessible cgroup pids/memory files were absent. No cap was raised and no retry is planned until the thread/cache failure has a source-level diagnosis.

Follow-up retry on 2026-12-11 used the same existing cache and the same
1.5 GiB / 60 CPU-second limits with `LEAN_NUM_THREADS=1`. The named
`IntermediateField/Basic.olean.private` artifact was present. Nix entered the
local flake, then Lean again exited 134 with `failed to create thread`; no new
checker log or `.olean` was produced, and no Lean process remained afterward.
The startup cause remains undiagnosed. This does not verify the draft or the
finite table results. Do not repeat this execution path until a materially
different, source-diagnosed path is available. See N-R028.

### Response to constructive C-R017

The event-set collision and recurrence have no current sound map to a B06
intermediate: the collision is for a one-hole template, while the B06
same-suffix endpoints are closed S-only trees and no inert origin is proved
opaque throughout their strict-LO traces. The recurrence is exact as an
all-term description of one-step events, but rewrite-closure of its event
sets is open; N-R025 disproves sufficiency for arbitrary one-hole
`Pre*(G)`. Leaf count and right-spine depth are both silent on the exact
same-suffix reformat pair. No further B06 invariant is claimed. The coordinator
duality results add no adapter or growing-path obstruction: D02.5's marked
word condition is conditional on a sound marked path, and the literal-cycle
obstruction does not cover distinct growing representations. Continue the
B10 search for a transition-closed refinement only within the unchanged
resource limits.

The constructive lane's later C-R019 result (reviewed at `e6130d7`) adds equal
left-spine depth to C-R016's exact +44 leaf difference and C-R017's equal
right-spine depth for the same-suffix B06 reformat endpoints. These three
endpoint facts are compatible with reachability but do not prove a path or a
stepwise encoding into B10's one-hole templates. No B06 transfer or fourth
invariant is claimed; see N-R030.

### Full context-map transition collision — N-R031

The full event signature still loses the position of an event. Let
`Q = (((S S) S) S)`, `A = h Q`, and `B = h (Q S)`. Both one-hole sources
have G-state 3, head descriptor `(3,)`, and one full-map event: local profile
`(0,0,0)` with the constant-3 map. The source redex is at `R` in A and `RL`
in B. A's unique contraction yields the normal form `h ((S S) (S S))`, with
no events. B's contraction yields `h (((S S) (S S)) S)`, with a new event
`((0,2,0),3)`. The probe checks these successors both by its recursive
annotation and explicit redex-address enumeration.

This is a bounded exact counterexample to the proposed transition closure of
the full context-map event-set quotient. The through-nine-leaf census still
has no conflicting two-step G-hit result within a full-signature class; that
fact does not restore transition closure or prove the signature decides
`Pre*(G)`. Reproduction and bounds are recorded in N-R031. A useful next
refinement must explain redexes exposed next to a contraction while avoiding
an unbounded encoding of the entire tree.

### Addressed event signatures also fail transition closure — N-R032

Add each exact redex address to the preceding full-map event signature. The
small templates `A = ((S S) h) S` and
`B = ((S S) ((S S) h)) S` still collide: each has G-state 3, head descriptor
`(3,)`, and a sole root event with local profile `(0,1,0)` and identity
context map. After that root step, A becomes `((S S) (h S))`, with no redex.
B becomes `((S S) (((S S) h) S))`, whose right child is a new redex with
profile `(0,1,0)` and context map
`(5,1,5,3,4,5,12,17,8,14,10,22,12,13,14,23,24,17,18,14,20,24,22,23,24,1)`.

The exact probe checked the source signatures and successor signatures and
matched the contractions against explicit address enumeration. It found the
pair after 375 generated templates and 62 addressed signatures, stopping at
the first collision under the unchanged 128 MiB / five CPU-second limit.
This is a finite counterexample to address-augmented transition closure, not
a complete domain census, a Lean result, or a B06 obstruction. The missing
information here is the internal spine shape of the contracted arguments,
which determines the newly exposed redex. See N-R032.

### Further transition-signature failures — N-R033 through N-R035

Three successively richer finite annotations still fail to determine the
successor annotation sets on the bounded one-hole domain:

- Capping each redex argument's left-spine arity and retaining its head leaf
  separates N-R032 but fails on
  `((S S) ((S S) h)) S` versus `((S S) ((S h) S)) S`. The sources agree on
  profile `(0,1,0)`, identity context map, and descriptors
  `((S,0),(S,2),(S,0))`; their reducts expose profiles `(0,1,0)` and
  `(1,0,0)` respectively (N-R033).
- Recording the G-states of each argument's first three left-spine arguments
  still fails on `h (Q S)` versus `h (Q (S S))`,
  `Q = (((S S) S) S)`. The redex itself is identical; the right sibling at
  its parent differs in G-state 0 versus 2, changing the new event profile
  from `(0,2,0)` to `(0,2,2)` (N-R034).
- Adding the nearest parent side and sibling G-state still fails on
  `h (Q S)` versus `(h S) (Q S)`. Both source events have nearest frame
  `(L,0)` and constant-3 whole-context map; after contraction their new
  nearest frames are `(R,1)` and `(R,3)` (N-R035).

The capped runs found these witnesses after 376/66, 828/189, and 940/222
generated-term/signature counts. Each scan stopped at its first collision;
none is a complete nine-leaf census. The output includes explicit source and
successor signatures and checks each transition against direct redex-address
enumeration. The repeated pattern suggests a compositional context
transformer over a finite root interface may retain the necessary information
without storing the entire frame list. This is only a next proof candidate;
no such finite transformer or Lean theorem has yet been established.

### Parametric fixed-frame-window obstruction — N-R037

For each fixed `k ≥ 1`, define the left-associated wrapper
`C₀[t]=t`, `Cₙ₊₁[t]=Cₙ[t] S`, with
`Q = (((S S) S) S)`, `V = ((S S) (S S))`, and the one-hole templates
`Aₖ = h (Cₖ[Q])`, `Bₖ = (h S) (Cₖ[Q])`.

Both sources have exactly one redex, the Q occurrence at `R L^k`, with local
G profile `(0,0,0)` and identical argument spine data. The nearest k context
frames are `(L,0)^k` in both. Their whole-term G-state is 3 and their full
unary context maps are constant 3: the outer left sibling is h (state 1) in
A and h S (state 3) in B, and either row maps every input to 3. Their head
descriptors also agree. Thus any event signature retaining this data and
only a fixed k-frame window identifies Aₖ and Bₖ.

After Q contracts to V, `V S` is the unique new redex at `R L^(k-1)` with
profile `(0,2,0)`. Its nearest k frames contain `(k-1)` copies of `(L,0)`,
followed by the outer frame `(R,1)` for A and `(R,3)` for B. Therefore the
successor k-window signatures differ. This proves that no fixed nearest-frame
cutoff closes the current event-signature transition rule, for any k; it
does not rule out a finite compositional context transformer that folds an
arbitrarily deep context into a finite interface.

The probe checked k=1 through 12 under 128 MiB / five CPU seconds, including
exact source and target redex addresses, profiles, context maps, and signature
comparisons. It agrees with the paper induction but is finite corroboration.
No Lean theorem has been added; see N-R037.

### Candidate finite root-spine interface — N-R040

To replace the failed fixed-frame windows, the probe tested the compositional
signature consisting of the whole G state, the root left-spine head kind,
arity capped at three and G states of its last three arguments, together with
the full-map event signature (each redex's local G profile and unary
G-context map).

This interface is not transition-closed. Let
`Q = (((S S) S) S)`, `A = h Q`, and `B = h (Q S)`. Both sources have G state
3 and root descriptor `('h', 1, (5,))`. Each has one `(0,0,0)` event with
constant-3 whole-context map. A's redex is at `R`; B's is at `R L`. The unique
reduct of A has no redex. The unique reduct of B exposes a root redex at `R`
with profile `(0,2,0)` and constant-3 map. Thus G state 5 for the root
argument, even combined with its finite root-spine descriptor, does not retain
the argument's internal event placement.

The bounded script found this after 183 generated one-hole terms: 37
state-3/redex candidates and 36 signatures before the first collision. It
checked the four source/successor steps against direct redex-address
enumeration under the existing 128 MiB and five CPU-second limits. The scan
stopped at the first collision, so these counts are not a complete census.
This is a concrete failure of one finite compositional candidate, not a claim
that all finite interfaces fail. The next candidate must compose child event
and context actions, rather than propagate only the child's G state; define
that algebra and prove its application rule before expanding the search.

### Finite root-context transformer — N-R041

The next candidate gives every term a state in the finite algebra
`Q = G × HeadKind × Arity₃ × LastArgG`, where `G` is the 26-state G algebra,
`HeadKind` distinguishes S from the inert hole, `Arity₃` caps the left-spine
arity at three, and `LastArgG` records the G state of the outermost spine
argument (zero when there is none). Thus `|Q| = 5,408`, and the state is
compositional under application. A redex event records the three argument
states in Q and the exact context function `Q → Q`, represented by its output
on every abstract Q state. Context functions compose across arbitrary depth.

Even this signature is not transition-closed. Let `Q₀ = (((S S) S) S)`,
`A = S (h Q₀)`, and `B = S (h (Q₀ S))`. Both have root state
`(3,0,1,3)` and a single redex whose three Q argument states are
`(0,0,0,0)`. Their complete context functions agree on all 5,408 Q states.
The redexes are at `R R` and `R R L`. Contracting A leaves no redex; after
contracting B, a redex appears at `R R` with argument Q states
`(0,0,0,0)`, `(2,0,1,0)`, `(0,0,0,0)`. The finite transformer therefore
retains arbitrary context depth but still omits an event-bearing distinction
that matters in a redex argument.

The source equality has a short paper proof from the G table. Its row 1 is
constant 3 and `g[0,3]=3`. For any abstract state `x`, the two contexts
`S (h x)` and `S (h (x S))` both have Q state `(3,0,1,3)`: applying `h`
resets either child to G state 3, then the outer S has one argument of state
3. Thus their context maps agree on every Q input, not just on realized
terms. The inner redex Q₀ is identical in both sources. After Q₀ contracts
to `((S S) (S S))`, the first target has no redex; the second contains that
contractum applied to S and hence exposes the new redex. The bounded replay
checks these calculations against the concrete table and redex enumerator.

The exact one-hole scan through seven leaves stopped at this first collision:
435 generated terms, 120 G-state-3 redex candidates, 117 signatures.
Recursive and direct redex enumerations agreed for both sources and their
successors. The probe ran under the existing 128 MiB and five CPU-second
caps. This is a counterexample to this specified finite algebra and event
signature, not to every finite interface; no Lean verification was obtained.
The next proof target is a compositional context action that tracks
event-bearing states. Another fixed-depth refinement would repeat the issue
already exposed by N-R037.

### Event-bearing context probe — N-R042

To test how a surrounding context treats an input that itself contains an
event, the probe term is `P = ((S S) S)`. It has S-spine arity two and no
redex; `P S` has an S redex at its root. For each event, the signature adds
the N-R041 finite signature of the complete source context after substituting
P at that event address. This is one fixed input probe for the context action,
not a representation of the full function on all event-bearing states.

The probe distinguishes the two N-R041 sources: replacing Q by P produces
`S (h P)` versus `S (h (P S))`; only the latter has an event. The bounded
one-hole scan through six leaves covered all 351 terms of those sizes. Among
them 100 state-3 terms had redexes, giving 100 distinct probe signatures and
no transition collision. The seven-leaf term in the N-R041 pair is outside
the scan and was compared directly. The exact substitutions and source and
successor redexes were checked by direct enumeration under 128 MiB and five
CPU seconds.

This is limited positive evidence for the probe. It is not a transition
closure result for larger terms, and the N-R041 root state is not yet proved
compositional for event formation: its last-argument-only summary need not
determine a new root redex when another argument is appended. Define an
event-bearing finite algebra with enough spine data to compute root events,
measure its state/table cost under the existing caps, and prove its application
rule before extending the search. No Lean theorem was added.

### Exact two-tail event algebra — N-R043

Define an abstract root state as `(G, head kind, arity capped at 3, tail)`,
where `tail` stores the last zero, one, or two spine-argument G-states as
appropriate. Application combines G-states with `gOp`, retains the left head
kind, caps the arity after appending the right operand, and retains the last
two argument states. The algebra has
`26 × 2 × (1 + 26 + 26² + 26²) = 71,708` states. It determines whether a
new application forms a root redex and that redex's local G profile.

For every redex event, retain its local profile and its context function on
these abstract states. At `app(l,r)`, events from the left child are lifted
through `x ↦ app(x,r)`, events from the right through `x ↦ app(l,x)`, and a
root event is added with identity context exactly when `l` is S-headed with
spine arity two. Structural induction gives the exact event set for any finite
template. The algebra and recurrence are paper-defined; the full event
powerset/function space was not materialized.

The N-R041 pair `S (h Q)` and `S (h (Q S))` remains a collision even under
this complete context-function signature. For every abstract input `x`, both
`h x` and `h (x S)` have G-state 3 because G row 1 is constant 3; the outer
S context maps both to `(3,S,1,[3])` because `gOp(0,3)=3`. Their source
redex Q has the same three S-argument profiles. After contraction, the first
term has no event, while the second exposes `(V S)` at address `RR` with
profile `(0,2,0)`.

The bounded script evaluated both context maps on all 71,708 abstract inputs,
compared event signatures, and checked both successors by direct redex
enumeration under 128 MiB / five CPU seconds. This is exact corroboration of
the finite witness and table calculation, not Lean verification. It rejects
this specified event signature as a transition-closed quotient only; no
general impossibility result follows. Next characterize the context action on
event-bearing values symbolically and look for a compact representation before
any further census.

### Compositional higher-order lift — N-R044

The N-R042 probe can be understood as separating the next event-bearing
context action. Let H0 be the exact 71,708-state root algebra. Let H1 consist
of an H0 state together with the finite set of redex events, each carrying a
local G profile and a context function H0→H0. The N-R043 application rule
computes the H0 component and composes/lifts each child event set, adding a
root event when applicable. Therefore application is a well-defined operation
on H1, and every context induces a function H1→H1.

The contexts around the N-R041 redex distinguish the H1 input `P=((S S) S)`:
P has no redex, but P S has a root redex. Hence `S (h P)` and
`S (h (P S))` have different H1 event components, and the corresponding
context functions on H1 are unequal. Annotating each redex with this full
H1-context function separates the N-R041 collision. This recovers N-R042's
fixed probe as a witness for the compositional next lift.

This is a symbolic finite-carrier argument; H1 and its endomorphism space were
not materialized. It resolves only the named collision at this refinement
level, not transition closure or a uniform bound on refinement depth. Next
seek a structural collision family that forces deeper event-action data, or
show that a bounded lift suffices for the B10 question.

### Lean runtime diagnostic — N-R046

The pinned local Lean 4.33.1 binary failed even on `--help`, before parsing,
with `failed to create thread`. The failure persisted under a 1.5 GiB virtual
memory / five CPU-second cap, with `-j1`, one-CPU affinity, and a 1 MiB stack.
No N-R043/N-R044 source was compiled, so those remain paper arguments with
bounded evidence only. Do not repeat the unchanged route; a materially
different runtime diagnosis is needed before the next Lean replay. Search
limits remain 128 MiB / five CPU seconds.

### Affine event-context transformer — N-R048

The higher-order event context action admits a structured finite summary.
Let Q be the 71,708-state root algebra and E the finite set of event
signatures `(local profile, Q-context map)`. A context C induces a root
function `f_C:Q→Q` and a boundary-event function `b_C:Q→Finset E`, recording
events contributed by the context outside its hole for each input root state.
For an event set X, the exact action is
`(q,X) ↦ (f_C(q), f_C*[X] ∪ b_C(q))`, where `f_C*` preserves the local
profile and postcomposes each event's context map with `f_C`.

Composition has the affine law
`(f,b)∘(g,c)=(f∘g, q↦f*[c(q)] ∪ b(g(q)))`.
It follows by expanding the two event unions after substituting one context
inside another. Induction on the context grammar and N-R043's event recurrence
gives the action: left/right application lift existing events, while root and
context-side events are exactly the boundary function `b_C`.

For the N-R041 contexts `C0[x]=S(h x)` and `C1[x]=S(h(x S))`, their root
functions are equal on all Q states (N-R043). Yet `b_C0(q)=∅`, while `b_C1(q)`
contains the event formed at `x S` exactly when q has S head and spine arity
two. That is `26×26²=17,576` states of Q. The N-R042 probe P is one concrete
witness. This identifies a finite compositional representation of the
residual-position effect C-R028 highlighted, with no fixed frame-depth
assumption.

This is a paper proof; the boundary function and its function space were not
materialized or Lean-checked. It does not establish transition closure or
decidability of `Pre*(G)`. The targeted replay
`ulimit -v 131072; ulimit -t 5; python3
problems/wolfram-s-combinator/search/examples/b10_residual_event_transformer.py`
exited 0 under 128 MiB / five CPU seconds. It parsed the pinned G table,
checked `f_C0=f_C1` on all 71,708 root states, and found exactly 17,576 states
where the extra frame contributes its root event; the profile assertions and
P witness passed. This is bounded finite-table corroboration, not a proof of
the general composition identity. The symbolic frame updates are given in the
following N-R050 section; N-R052 tests their transition-closure limit.

### Symbolic frame updates for affine event actions (N-R050)

The affine transformer has direct constructor equations. Write `⊙` for the
root-state application operation on Q. For `s∈Q`, define
`L_s(q)=q⊙s` and `R_s(q)=s⊙q`; their lifts send `(profile,φ)` to
`(profile,L_s∘φ)` and `(profile,R_s∘φ)`. Let `ρ(a,b)` be the singleton root
event with identity context map when `a` is S-headed with spine arity two,
and the empty set otherwise. Let the fixed side term t have summary `(r,Y)`.

If C has affine summary `(f,b)`, then the context `C[□] t` has
`f_L=L_r∘f` and

```text
b_L(q) = L_r*[b(q)] ∪ R_{f(q)}*[Y] ∪ ρ(f(q), r).
```

The context `t C[□]` has `f_R=R_r∘f` and

```text
b_R(q) = R_r*[b(q)] ∪ L_{f(q)}*[Y] ∪ ρ(r, f(q)).
```

These follow by the exact event recurrence at application: lift events from
the left child through `□ t`, lift events from the right child through
`t □`, and add the root event iff the left child is a saturated S prefix.
They give a finite, compositional way to compute every context action from
the actions of its frames and the fixed side-term summaries. The N-R048
finite check verifies the root-event guard for all 71,708 Q states in the
special case `C=□`, `t=S`; it does not independently test the full event-map
updates above.

For `C0[x]=S(h x)` and `C1[x]=S(h(x S))`, the full affine summaries differ
because `b_C1(P)` contains the newly exposed event at `P S`, while
`b_C0(P)=∅`, for `P=((S S) S)`. Thus the transformer records the particular
residual/following-argument distinction from C-R028 and separates the
N-R041 source collision. It still does not retain explicit redex addresses
or establish that an arbitrary strict-LO successor summary can be recovered
from the unordered event set. Transition closure, a uniform lift bound, and
`Pre*(G)` decidability remain open. Paper proof only; no Lean check.

### A small transition collision for the affine event summary (N-R052)

The affine context action repairs the particular N-R041 collision, but the
event descriptor still uses only a G-state triple for the redex arguments.
This loses information needed by the next event profile. Let

```text
a = S (S ((S S) S))
b = S ((S (S S)) S)
T_a = S a S S
T_b = S b S S
```

Both `a` and `b` are normal, have G state 16, and differ in Q's last-spine
state (7 versus 10). Each source `T_a`, `T_b` has exactly one redex, at the
root. Their common summary is root Q state `(14,S,3,[0,0])` and event
`((16,0,0),(id,∅))`; the affine context is the identity in both cases. The
forced steps are

```text
S a S S -> (a S)(S S)
S b S S -> (b S)(S S).
```

The reducts have equal root Q state `(14,S,3,[0,2])`, but each has one root
redex with event profile `(7,0,2)` and `(10,0,2)`, respectively. Hence the
current `(root Q, {(G-profile, affine-context)})` summary is not transition-
closed. It omits the first argument's trailing-spine Q state. Upgrading local
profiles to Q triples is the next candidate; this example does not refute
that refinement or all finite abstractions.

Exact replay:

```sh
ulimit -v 131072; ulimit -t 5
python3 problems/wolfram-s-combinator/search/examples/b10_affine_summary_collision.py
```

It passed under 128 MiB and five CPU seconds, checking the pinned table values,
payload normality, unique source redexes, equal source summaries, both exact
native contractions, and unequal successor event profiles. This is finite
exact evidence, not Lean verification. The checker reproduces this concrete
calculation; it is not a search over larger terms.

### Q-triple events still do not close the successor update (N-R054)

The N-R052 gap is not fixed by recording Q states for each of the three
arguments of a redex. Reuse
`a = S (S ((S S) S))`, `b = S ((S (S S)) S)`, with equal G state 16 but
`q(a)=(16,S,1,[7])` and `q(b)=(16,S,1,[10])`. Put
`u=S a S`, `v=S b S`; these are normal and share Q state `(9,S,2,[16,0])`.
The one-hole sources

```text
T_a = h (S u S S)
T_b = h (S v S S)
```

have the same root Q state `(3,h,1,[14])`, one redex at address `R`, the
same Q-triple `(q(u),q(S),q(S))`, and the same context action `h[□]` with no
boundary event. Their strict-LO steps are

```text
h (S u S S) -> h ((u S)(S S))
h (S v S S) -> h ((v S)(S S)).
```

Each result has one LO redex at address `RL`. These redexes share the same
context `h(□ (S S))`, but their Q-triples are
`(q(a),q(S),q(S))` and `(q(b),q(S),q(S))`. The successor event summaries
therefore differ. The information lost is below the immediate redex argument:
contraction applies `u`/`v` to `S`, exposing `a`/`b` as the first argument
of a new redex, while the Q state of `u` stores only their common G state.

The exact replay
`ulimit -v 131072; ulimit -t 5; python3
problems/wolfram-s-combinator/search/examples/b10_qprofile_summary_collision.py`
passed under 128 MiB/five CPU seconds. It verifies the pinned table values,
normality, source and successor redex addresses, equal source summaries, and
the two exact reductions. This rejects the Q-triple enrichment specifically;
it does not rule out every finite refinement or decide `Pre*(G)`.

### No fixed nested-spine profile depth closes the event update (N-R055)

Define finite term summaries recursively. `Q_0(t)` is the current root
interface Q: G state, head kind, capped left-spine arity, and last two
left-spine argument G states. Let `args(t)` be the left-spine argument list.
For `k≥0`, set

```text
Q_(k+1)(t) = (Q_k(t), last₂([Q_k(x) for x in args(t)]))
```

This is compositional: `args(u v)=args(u) ++ [v]`, so the new trailing
annotations are obtained from u's stored last-two values and `Q_k(v)`. Each
level is finite by induction. The event profile at level k records the three
Q_k states of a redex's arguments, with its exact affine context action.

Let `W(t)=S t S`, and take the normal payload pair `a,b` from N-R052. They
have equal G state 16 but `Q_0(a)≠Q_0(b)`. `W` preserves normality. By
induction on k:

```text
Q_k(W^k(a))     != Q_k(W^k(b))
Q_k(W^(k+1)(a))  =  Q_k(W^(k+1)(b)).
```

The base case is the payload pair and the fact that Q_0 of `W(t)` depends on
the G state of t. At the induction step, `Q_(k+1)(W^(k+1)(t))` stores the
equal Q_k summary of the whole wrapper and the differing Q_k summary of its
preceding spine argument; adding one more wrapper moves that argument beyond
the retained two-level suffix.

For any fixed k, put `u=W^(k+1)(a)`, `v=W^(k+1)(b)`. The one-hole sources
`h(S u S S)` and `h(S v S S)` have the same Q_k root state and a single
matching Q_k-triple LO event at address `R`, in the shared context `h[□]`.
Their forced reducts are `h((u S)(S S))` and `h((v S)(S S))`. Each has one
next LO redex at `RL`, in the shared context `h(□ (S S))`, but its first
Q_k argument is `W^k(a)` versus `W^k(b)`. Therefore the successor summaries
differ for every fixed k, even with the exact affine context action attached.

This is an all-k paper proof for this particular nested-spine hierarchy. It
does not rule out other finite algebras or prove non-regularity of `Pre*(G)`.
The bounded replay
`ulimit -v 131072; ulimit -t 5; python3
problems/wolfram-s-combinator/search/examples/b10_spine_profile_hierarchy.py`
passed for k=0..8 under 128 MiB/five CPU seconds, checking exact source and
successor event profiles and LO addresses. It corroborates, but does not
prove, the general induction; no Lean check was made.

### A finite tree automaton separates the N-R055 witness families (N-R057)

The all-depth collision in N-R055 is specific to its recursively nested
last-two-spine summaries. Let `a,b` be its two distinct normal payloads and
`W(t)=S t S`. Define the regular tree grammars

```text
A ::= a | W(A)
B ::= b | W(B).
```

Neither base has the outer shape `W(t)` (their left-spine arity is one,
whereas a W-wrapper has arity two). The languages are disjoint: from any
equality `W^m(a)=W^n(b)`, strip the common outer wrappers using injectivity of
W; if the exponents then agree it implies `a=b`, and if they differ one base
must itself be a W-wrapper. Both are impossible. The grammar is a finite
bottom-up nondeterministic tree automaton: compile the two finite base trees
as singleton patterns and add wrapper states for `(S,A)` then `(WA,S)` and
similarly for B. Its powerset determinization is a finite compositional
annotation with distinct states on every `W^n(a)` and `W^n(b)`.

The reproducible checker
`search/examples/b10_wrapped_seed_automaton.py` constructs this 11-state
nondeterministic automaton and evaluates its determinized transitions on the
two wrapper orbits. Under 128 MiB and five CPU seconds it verified depths
0..128; each orbit remained in a distinct singleton deterministic state
(`{A}` versus `{B}`). Command:

```sh
ulimit -v 131072; ulimit -t 5
python3 problems/wolfram-s-combinator/search/examples/b10_wrapped_seed_automaton.py
```

The induction and regular-language argument prove separation for all depths;
the finite replay only checks the explicit transition implementation. This
annotation is not shown to close the full LO event/context update or decide
`Pre*(G)`. It prevents promoting N-R055 to an impossibility result for all
finite algebras.

### The N-R057 automaton does not separate the B06 increment endpoints (N-R059)

Constructive C-R045 requested an audit of N-R057 against the exact B06
positive-increment-to-next-entry pair in C-R039. The N-R057 automaton has
state-generating singleton patterns for `a` and `b`, and wrapper transitions
for `W(t)=S t S`. Each root pattern has left-spine arity at most two. Hence
any S-headed term with root spine arity at least three evaluates to the empty
determinized subset: no singleton-pattern or wrapper transition can produce
a state at that root. Extend its alphabet to `Tpl` by assigning every
inert `.hole i` leaf the empty subset state; all indexed holes use the same
transition, so the carrier remains finite.

The C-R039 source term unfolds to spine arguments
`[S,tower 1,payload,tower 3 payload] ++ sourceSuffix`, so its root has at
least four arguments. Its target unfolds to
`[S,tower 1,targetPayload,tower 3 targetPayload,callback] ++ targetSuffix`,
so its root has at least five. Both therefore map to the same empty
automaton state. The automaton is compositional and evaluates every
intermediate term, but this equality of endpoint states supplies no path
obstruction; an intermediate may have another state. No existing B10
event/protected-origin invariant gives a mapped path exclusion for C-R039.
The peer's bounded-history leaf-budget theorem is independent and was not
independently replayed here.

The checker additionally evaluated 36 representative S-headed terms of
spine arities 3 through 8, with arguments drawn from `S`, `a`, `b`, `W(a)`,
and two distinct holes; all states were empty. Command remains the N-R057
checker command above under 128 MiB / five CPU seconds. The universal arity
conclusion is from the automaton's finite transition grammar, not this finite
sample.

### Two- and three-suffix state-3 context frontiers (N-R061, N-R062)

As a narrow continuation of the unresolved pure-context state-3 branch, the
new checker `search/examples/b10_f3_context_extension.py` studies the exact
one-hole template `((f3Seed S) S)`. It reconstructs `f3Seed` and the F3/G
tables from `Foundation.lean`, retains the inert hole, and verifies that the
source has F3 and G states `(3,3)`.

The checker enumerates every unrestricted contextual S contraction by
recursively testing each tree node for an exact three-argument S redex. Its
complete distance layers 0 through 10 have sizes
`1,1,1,2,3,6,13,30,71,169,395` (692 distinct terms); no term is G-accepted.
It also checks that no term in those layers has outer form `(t S)` with `t`
S-headed of spine arity two, the exact root-redex boundary at which the
second appended slot would be activated.

Replay under the same limits:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'max_rss_kib=%M elapsed_sec=%e' \
  python3 problems/wolfram-s-combinator/search/examples/b10_f3_context_extension.py
```

The term cap is 800 and the leaf cap is 256. Generation of distance 11
reached the term cap; the complete ball stops at radius 10. The two-slot
replay used 19,124 KiB maximum RSS and 0.20 seconds. The checker then streams
the complete outgoing edges of the radius-10 layer. For the three-slot
context, deleting its final `S` maps all 692 terms through radius 10 onto the
two-slot ball, and all 692 per-source successor sets agree under this map.
All 2,072 outgoing edge instances from the distance-10 layer project exactly.
Of those, 2,065 targets under the 256-leaf limit have F3/G state `(3,3)` and
remain rejected; seven larger targets, up to 289 leaves, were not table
evaluated. The three-slot replay used 19,424 KiB maximum RSS and 0.29 seconds.

This is exact bounded graph/table evidence, not a Lean proof or an unbounded
exclusion from `Pre*(G)`. It illustrates the suffix boundary: the added S
remains passive while every reached base term avoids spine arity two. This is
only verified through the finite radius above; the older `f3Seed S` frontier
and the state-3 predecessor question remain unresolved.

### Non-materializing successor profiles through distance 11 (N-R063)

The prior checker retained radius-11 targets until the 800-term cap and skipped
seven targets above the 256-leaf cap. The current checker stops materializing
at the complete radius-10 ball and instead computes each radius-10 redex's
whole-target F3/G state and leaf count directly.

For a redex with arguments `a,b,c`, its local contractum table state is
`op(op(state(a),state(c)), op(state(b),state(c)))`. At each ancestor on the
address path, apply the sibling's state on the appropriate side of the table
operation. This folds the local result into the whole context. Its leaf count
is the source count plus `leaves(c)-1`, since the S rule copies exactly `c`.
Induction on the redex address proves these are the exact target summary and
size for any finite term. The checker compares this recurrence with explicit
successor trees for all 1,338 redexes from the complete layers 0–9, including
both F3/G states and leaf counts.

For both `((f3Seed S) S)` and `(((f3Seed S) S) S)`, the complete unrestricted
radius-10 ball has 692 terms. The 395 terms at distance 10 contain 2,072
redex occurrences; all summarized targets have F3/G state `(3,3)`. Thus no
G-accepted descendant exists through distance 11 for either specific context.
Their exact target leaf ranges are 111–288 and 112–289, respectively, without
constructing any target trees. For three slots, erasing the final `S` maps
all bounded layers to the two-slot ball and each summarized target state, with
its leaf count increased by exactly one.

Replay each mode under `ulimit -v 131072; ulimit -t 5`:

```sh
python3 problems/wolfram-s-combinator/search/examples/b10_f3_context_extension.py --slots 2
python3 problems/wolfram-s-combinator/search/examples/b10_f3_context_extension.py --slots 3
```

Measured maximum RSS/time were 18,332 KiB / 0.31 seconds and 19,128 KiB /
0.57 seconds. This exact bounded table result supersedes the prior seven-target
cutoff, but is not Lean verification or an unbounded `Pre*(G)` exclusion.
Other state-3 contexts remain unresolved.

### F3 certificate relation closure from context state 3 (N-R066)

The F3 safety certificate uses the sound transition relation `f3Rel` on the
23-state table, while its permanently protected core is `{16,19,20}`. I
computed the exact reflexive-transitive closure of the literal `f3PairMask`
relation from the outstanding context state 3. It is
`{3,7,8,16,17,18,19,20,21,22}`; the core accounts for only
`{16,19,20}`. Therefore certificate closure alone cannot classify all
descendants of a state-3 context as protected: its sound over-approximation
also admits states `{7,8,17,18,21,22}` outside the core. This does not show
that any of those states is realized by a reduction from `f3Seed S`, and it
does not weaken the existing core theorem. It identifies why a syntax- or
history-sensitive refinement is needed for the remaining state-3 class.

Reproduction, using only the checked-in pair/core masks:

```sh
ulimit -v 131072; ulimit -t 5
python3 problems/wolfram-s-combinator/search/examples/b10_f3_relation_closure.py
```

The assertion-based audit passed with 23 relation rows, 23 possible states,
23,536 KiB maximum RSS, and 0.01 seconds elapsed. This is exact finite
table evidence, not a Lean proof or a claim that the relation-allowed states
are concretely reachable.

The same low-cost audit now also reconstructs the pure F3 state set and the
exact one-hole context transitions. From context state 3, adjoining any pure
term on either side leaves state 3. From context state 16, a left extension
always enters 3; a right extension has output set `{3,16,20}` and enters 3
exactly when the pure sibling state is in `{3,5,7,10,11}`. From context state
20, left extensions have outputs `{3,16}` and enter 3 only for sibling state
3; right extensions have outputs `{3,16,20}` and enter 3 for sibling states
`{3,5,7,10,11}`. These are exact table-level first-entry conditions for the
finite context grammar, not a rewrite invariant. The expanded checker passed
at 23,316 KiB maximum RSS and 0.02 seconds. It does not show that arbitrary
reductions of these contexts preserve the grammar or stay at state 3.

### Short-path audit of small pure contexts (N-R068)

The checker `search/examples/b10_f3_context_short_paths.py` constructs every
context layer obtained from `f3Seed` by up to three successive applications
on either side, with each appended pure S sibling having at most four leaves.
For each term whose F3 state is 3, it confirms the direct G state is the
rejected sink 3 and exhaustively enumerates all contextual redexes through
three steps. It found no accepted descendant among 5,931 state-3 source
instances. The context layers contained 1, 18, 324 and 5,832 terms; the path
audit covered 12,389 first-step, 30,701 second-step and 97,331 third-step
redex occurrences.

Reproduction under the established cap:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'max_rss_kib=%M elapsed_sec=%e' \
  python3 problems/wolfram-s-combinator/search/examples/b10_f3_context_short_paths.py
```

The exact table/tree audit passed at 61,312 KiB maximum RSS and 1.40 seconds.
This is a bounded negative for a finite context grammar, not a Lean theorem,
an unbounded `Pre*(G)` exclusion, or a result for arbitrary pure contexts.

### Parametric seven-step prefix through first suffix activation (N-R074)

Let `d=f3D`, `p=f3P`, `a=f3A`, and let `r` be any template, including a
reducible one. The first seven strict-LO steps of `f3Seed r` are

```text
f3Seed r
  → ((S S d) (S d)) r
  → ((S (S d)) (d (S d))) r
  → ((S d) r) ((d (S d)) r).
```

Put `z=(d (S d)) r`. The remaining four steps are

```text
((S d) r) z
  → (d z) (r z)
  → ((p z) ((S h) z)) (r z)
  → (((a z) (S z)) ((S h) z)) (r z)
  → ((((S z) (S z)) (S z)) ((S h) z)) (r z).
```

The complete redex-address sequence is `L,L,root,root,L,LL,LLL`. The first
two contractions are the saturated active prefixes inside `f3Seed`; the third
consumes the appended `r`. The remaining steps contract `d z`, `p z`, and
`a z` along the left spine. LO head-prefix priority makes the trace
independent of reductions inside `r`.

The literal G table gives `G(d)=1`, `G(S d)=4`, and `G(d(S d))=3`. State 3 is
the sole rejecting state and is absorbing on either side. Hence `G(z)=3` for
all 26 suffix states, and every source and target in this seven-step prefix
has G state 3. In particular, the first suffix activation does not hit G.
This is a scoped strict-LO prefix result; other reduction choices and later
descendants are not classified.

The checker `search/examples/b10_f3_first_boundary.py` checks the exact tree
trace on two reducible suffix examples and audits the seven-step guard formula
for all 26 suffix states. Reproduction:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'max_rss_kib=%M elapsed_sec=%e' \
  python3 problems/wolfram-s-combinator/search/examples/b10_f3_first_boundary.py
```

It passed at 23,528 KiB RSS / 0.01 seconds. This is bounded table/tree
corroboration, not a Lean-checked theorem. See N-R074 in the mailbox.

### Eighteen-step strict-LO prefix from `f3Seed r` (N-R076)

The seven-step argument extends to contraction 18. The exact addresses are

```text
L, L, root, root, L, LL, LLL, LL, LLLLL, LLLLLL, LLLLLLL,
LLLLLL, LLLLLL, LLLLLLL, LLLLLLLL, LLLLLLLLL, LLLLLLLL, LLLLLLLLL.
```

At each stage the selected redex is earlier in leftmost-outermost preorder
than every occurrence of the suffix marker, or is an ancestor of one. Hence
replacing the marker by any template `r`, even a reducible term, does not
change the selected contraction. Evaluating the resulting target expressions
in the exact G table for all 26 possible values of `G(r)` gives state 3 at
every one of the 18 targets. The sources also have state 3, so this strict-LO
prefix never reaches the accepting set.

The updated `search/examples/b10_f3_first_boundary.py` verifies the symbolic
marker path and all 26 table cases, then checks the same addresses and states
for reducible suffixes `h` and `f3Seed`. Reproduction:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'max_rss_kib=%M elapsed_sec=%e' \
  python3 problems/wolfram-s-combinator/search/examples/b10_f3_first_boundary.py
```

It passed at 23,640 KiB RSS / 0.04 seconds. This is not Lean verification and
does not classify later strict-LO behavior, other strategies, or `Pre*(G)`.

### Local redex G-state triple is insufficient for the next-profile recurrence (N-R077)

For a redex `S x y z`, define the local profile as
`(G(x),G(y),G(z))`. On the exact strict-LO orbit from `f3Seed h`, contraction
17 and contraction 29 both have profile `(1,4,4)`. Their successor profiles
differ: contraction 18 has `(4,4,4)`, while contraction 30 has `(1,4,4)`.
The whole source and target stay at G state 3 in both cases. Thus no function
of the local triple alone gives the next redex triple on this orbit. This
finite collision says the recurrence needs residual syntax or position; it
does not rule out richer finite summaries.

The 30-step check is included in
`search/examples/b10_f3_first_boundary.py` and passed at 23,616 KiB RSS / 0.04
seconds under the established cap. This is not Lean verification. See N-R077
in the owned mailbox.

### Uniform 30-step profile collision for arbitrary suffixes (N-R078)

The opaque-marker audit extends the strict-LO prefix to 30 contractions. For
every suffix state in the 26-state G algebra, the same address sequence is
selected, every source and target remains at G state 3, and the local G-state
triples at contractions 17 and 29 are both `(1,4,4)`. The next redex triples
are `(4,4,4)` and `(1,4,4)`, respectively. At each stage the selected redex
is before every suffix occurrence in leftmost-outermost order, or contracts
an ancestor of the suffix, so the argument covers reducible suffixes as well
as inert ones.

The updated checker verifies all 26 suffix states and the reducible samples
`h` and `f3Seed`. It passed at 23,324 KiB RSS / 0.10 seconds under 128 MiB / 5
CPU seconds. This is exact bounded table/tree evidence plus a paper argument,
not Lean verification. It rules out a deterministic transition on the local
G triple alone for this family; richer summaries and later behavior remain
open. See N-R078 in the owned mailbox.

### Two-layer orbit-profile collision (N-R080)

On the exact strict-LO orbit from `f3Seed h`, define a finite syntax summary
`H1(t)` from its G state, a root-spine shape (non-S, or S with arity
capped at 0/1/2/3+ and the G states of its first three arguments), and the
set of G states of all one-step reducts. Define `H2(t) = (H1(t),
{H1(u) : t -> u in one step})`. Both summaries are finite-valued.
For a redex `S x y z`, its profile is `(H2(x), H2(y), H2(z))`.

Contractions 17 and 23 have identical H2 redex profiles, but the H2 profiles
at contractions 18 and 24 differ. Their simpler G argument triples are both
`(1,4,4)`; the following G triples are both `(4,4,4)`, although the H2 profiles
differ. Thus this
particular two-layer one-step summary still does not determine the next
profile on this orbit. This is an orbit-specific counterexample only; it does
not rule out other finite summaries, prove non-regularity, or classify later
LO behavior.

Replay, under the existing envelope:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'max_rss_kib=%M elapsed_sec=%e' \
  python3 problems/wolfram-s-combinator/search/examples/b10_f3_profile_depth2.py
```


### Finite profile decorated by redex-depth parity (N-R082)

Use the same finite-valued H1/H2 definitions as N-R080, with spine arity
capped at 0/1/2/3+. Across the 30-contraction strict-LO prefix from
`f3Seed h`, compare current redex profiles at steps 1–29 against their next
profiles. There is exactly one pair with equal H2 profiles and unequal next
H2 profiles: steps 17 and 23. Their selected redex depths are 8 and 11, so
adding depth parity separates this pair. H2 has 25 distinct profiles among
the 29 source steps; adding depth parity makes all 29 decorated profiles
distinct. Thus the bit separates the collision but supplies no repeated state
from which to read a reusable update.

The replay is `search/examples/b10_f3_profile_depth2.py`; it passed at
23,696 KiB RSS / 0.02 seconds under 128 MiB / five CPU seconds. This bounded
negative only shows that this parity refinement leaves no repeated profile in
this fixed prefix. It is not a transition closure theorem for all terms,
arbitrary suffixes, or `Pre*(G)`, and it does not establish that H2 is a
congruence or a regular-language classifier.

### Product rewrite-relation over-approximation from F3 seed contexts (N-R083)

The finite checker `search/examples/b10_f3_product_rewrite_closure.py` uses the
checked-in 60-state F3×G product table. Closed pure terms generate 37 product
states; arbitrary templates generated from S and the hole generate all 60.
The product state of `f3Seed` is 53, projecting to `(F3,G)=(16,3)`. Its
one-hole pure-context closure is `{3,53,57}`, projecting to
`{(3,3),(16,3),(20,3)}`.

For all template product states x,y,z, the checker projects a root contraction
from `(((S x) y) z)` to `((x z)(y z))`, then closes source/target pairs under
left and right application by any template state. This gives 55 abstract
one-step pairs and is a sound over-approximation of `SymbolicStep` on the
product algebra. Its transitive state closure from `{3,53,57}` has 18 states,
14 of which have G-accepted projections. The shortest abstract escape is
product state `3 -> 13`, with projections `(3,3) -> (3,1)`.

This shows the unrefined F3×G product relation cannot certify that all
reductions of pure contexts around `f3Seed` remain G-rejected. The edge
relation forgets term identity, so its one-edge escape is not itself a
concrete descendant of a seed context. No concrete accepted path is claimed;
this is a finite abstraction failure, not a counterexample to exclusion or a
`Pre*(G)` classification. The run passed at 23,708 KiB RSS / 0.06 seconds
under 128 MiB / five CPU seconds. No Lean proof was attempted.

Next, any stronger certificate must retain enough origin/context information
to compose successive projected steps without identifying unrelated terms
solely by their F3×G state.

### Reachable single-mark product syntax states (N-R085)

The existing exact evaluator `b10SingleMarkEval` has state type
`Q × Finset Q`: the ordinary component evaluates the term with holes erased
to S, and the set records the evaluations obtained by marking each hole
occurrence separately. I added the bounded table replay
`search/examples/b10_single_mark_product_closure.py`, using the checked-in
60-state F3×G product algebra. The replay verifies both product projections
on all 3,600 ordered state pairs before computing closures.

The bottom-up closure of all S-and-hole templates has exactly 258 reachable
summary states. Of these, 221 have at least one marked projection; those
states use 21 distinct marked Q-values, and 73 have every marked projection
G-accepted. Forty marker-bearing states contain a marked projection whose F3
component is in `{16,19,20}`. The pure closed-term component still has its
known 37 states.

For `f3Seed` with one hole, the exact single-mark summary is ordinary erased
state 15 and marked projection `{53}`. Closing this summary under all pure
left and right application contexts gives 11 reachable summaries. Their
marked projection values are exactly `{3,53,57}`, and none has all marked
projections G-accepted. This agrees with the earlier pure-context projection
calculation but also retains the ordinary erased state and the set-valued
mark data.

The checker completed under 128 MiB virtual memory and five CPU seconds at
23,468 KiB RSS / 0.07 seconds. This is exact finite evaluation of the
reachable syntax-state closure, not Lean verification. No symbolic rewrite
edge was computed here, so the result proves no transition closure,
`Pre*(G)` exclusion, or B06 transfer. Next derive the root-rewrite action on
these summaries, close it under arbitrary template contexts, and test whether
the 11-state seed-context set has a rejecting forward-closed over-approximation
without splicing incompatible term representatives.

#### Root-redex escape scan stopped at the existing CPU cap

A follow-up extension enumerated summary triples to test whether any root
redex has a source signature in the 11-state seed-context set and a target
whose marked projections are all G-accepted. The run was stopped by the
existing five-CPU-second limit (signal 9; GNU time reported 23,752 KiB RSS and
5.04 seconds). Output was buffered, so no candidate or complete-scan result
was obtained. This is not evidence for or against forward closure. The
temporary scan code was removed; the committed syntax-closure replay remains
the reproducible N-R085 artifact. Do not rerun this triple scan unchanged.
Next derive an indexed/bitset test from the compositional table maps before
attempting any broader relation closure.

### Single-mark state is not a forward-closed rejecting certificate (N-R087)

The indexed prefix pass found 190 distinct summaries for `S x y` and 29,431
`(prefix,z)` pairs whose source summary lies in the seed-context set. Those
pairs represent 16,994,910 argument triples. A second pass precomputed the
G-accepting conditions as 60-bit masks and stopped at the first abstract
escape. It examined 12,620,608 triples before finding one. The complete
root-source relation and contextual closure were not enumerated.

The found summary edge is

```text
(31,{3}) -> (31,{48})
```

The source signature `(31,{3})` belongs to the exact 11-state pure-context
closure around `f3Seed`. The one-hole template redex producing this edge has
arguments

```text
x = ((S ((S S) (S S))) S)
y = (S (((S S) (S h)) S))
z = ((S S) (S S))
```

with applications left-associative, so its native root step is
`(((S x) y) z) → ((x z) (y z))`. The ordinary erased evaluation is 31 on both
sides. The marked projection changes from Q-state 3, whose G projection is
rejecting state 3, to Q-state 48, whose G projection is accepting state 25.
The checker verifies the argument summaries are reachable in the exact
bottom-up template closure, the source summary is in the seed-context set,
and the target's marked projections are G-accepted.

This is a concrete one-step witness that the single-mark summary merges a
seed-context representative with another term that has an accepting
successor. Therefore no forward-closed rejecting certificate that depends
only on this summary state can contain the full seed-context summary set.
It does not show that the displayed redex is reachable from `f3Seed`, and it
does not exclude a refinement that retains more residual syntax or context.

Replays under the existing 128 MiB / five CPU-second envelope:

```sh
ulimit -v 131072; ulimit -t 5; python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --root-candidate-count
ulimit -v 131072; ulimit -t 5; python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --root-accepted-escape
ulimit -v 131072; ulimit -t 5; python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge
```

The candidate count completed at 23,784 KiB RSS / 0.17 seconds. The indexed
bitset pass stopped at the first witness at 63,036 KiB / 4.87 seconds; the
targeted edge verification passed at 23,636 KiB / 0.07 seconds. These are
bounded table computations, not Lean verification or a full abstract
reachability closure. No B06 map follows. The finite carrier is now ruled out
as a sufficient forward-closed certificate in its current form; next retain
the decomposition of the root/context or identify a smaller exact class of
summary collisions to refine without repeating the 17-million triple scan.

#### A root-arity descriptor separates this witness pair (N-R088)

The `--verify-root-edge` replay retains concrete syntax representatives. It
confirms the redex source term has S-headed spine arity 3. It also builds a
pure application context around the literal `f3Seed` whose single-mark
summary is the same `(31,{3})`; this context term has S-headed spine arity 4.
Thus a finite root descriptor that distinguishes arity 3 from arity 4 splits
this particular signature collision. The earlier H1 profile used a 3+
category, which would not split it; an exact-at-4 (or 4+) category is needed
here.

The representative context is

```text
((((S (S S)) S) ((S ((S ((S S) S)) S)) (S h))) ((S S) S))
```

Its summary and arity are computed directly from the finite table. This does
not establish that an arity-enriched summary is forward-closed: contextual
redexes can lie below the root, and no full relation was constructed. The
targeted replay passed at 23,496 KiB RSS / 0.07 seconds under 128 MiB / five
CPU seconds. Next preserve the outer context action as well as the root
descriptor, and test whether it distinguishes all abstract escapes.

### Arity alone fails after context lifting; argument summaries split this pair (N-R089)

The arity-context mode exhaustively closes the displayed edge and the seed
under all pure left/right application contexts, with root arity capped at 4
(categories 0,1,2,3,4+). It finds 49 pure `(Q-state, arity)` shapes, 17
seed-context `(single-mark summary, arity)` states, and 23 context-lifted
edges of the displayed witness. Twelve lifted edges have an all-marked-G
accepted target and a source descriptor also attained by a pure context of
`f3Seed`.

The simplest matched edge applies a pure S suffix to the original redex step:

```text
R S → T S
```

where `R = (((S x) y) z)` and `T = ((x z) (y z))` are as above. The source
`R S` has signature `(31,{3})`, S-headed arity 4, and first three argument
summaries `[(38,∅),(23,{29}),(8,∅)]`. The matching pure-context representative
of `f3Seed` has the same signature and arity but first three argument
summaries `[(2,∅),(0,∅),(26,{50})]`. The target `T S` retains the marked
G-accepted state 25. The redex at the left child is also the strict LO step
for this displayed source.

Thus summary plus capped root arity still cannot certify rejection after
context action. The first-three full single-mark argument summaries separate
this particular pair, but this does not show they form a transition-closed
finite invariant. The check completed at 23,120 KiB RSS / 0.07 seconds under
128 MiB / five CPU seconds. Next test context-closed transitions with this
argument-enriched descriptor, using an explicit small state cap.

Reproduce the seed/context arity closure and this lifted edge check with:

```sh
ulimit -v 131072; ulimit -t 5
python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --arity-context-check
```

### Nested partial-S wrappers preserve the abstraction collision (N-R090)

Let `R` be the one-hole root redex from N-R087, `T` its one-step successor,
and `C` the pure application context around `f3Seed` with the same
single-mark summary. Define `R_0=R`, `T_0=T`, `C_0=C`, and recursively
`R_(k+1)=S R_k`, `T_(k+1)=S T_k`, `C_(k+1)=S C_k`.

The finite table replay finds the exact summary orbit

```text
R_0,C_0 : (31,{3})       T_0 : (31,{48}), marked G-state 25
R_k,C_k : (30,{3})       T_k : (30,{29}), marked G-state 4, for k >= 1
```

The second line is fixed by left application of S in the product table.
Consequently, every `R_k` has the same single-mark summary as a pure context
`C_k` around `f3Seed`, while `R_k` reaches the G-accepted `T_k` in one native
step. For k=0 the redex is at the root; for k>0 the wrappers `S t` each have
only one spine argument, so strict LO descends through their right children
and contracts at address `R^k`.

This family defeats any forward-closed rejection certificate based only on
the 258-state single-mark summary, even after arbitrarily many left-S
contexts. It also defeats descriptors that add only root arity and the
immediate first-argument summary: for k≥1, the wrappers have arity one and
their child summaries match at each layer. It is not a descendant of `C_k`
and does not prove `C_k` is outside `Pre*(G)`.

Leaf counts expose a possible finite refinement: `|R_0|=17`, `|C_0|=15`,
and `|T_0|=20`; each wrapper adds one leaf. Thus `R_k` and `C_k` differ by 2
leaves at every k, while `T_k` and `R_k` differ by 3. Leaf count modulo 3
separates the accepting-predecessor terms `R_k` from the seed contexts `C_k`
and is unchanged by this particular step. This does not show modulo-3 size is a
forward-closed certificate for the full B10 relation.

The bounded table orbit repeated after k=1 with the accepted marked G-state
4 fixed; the script checked source/context summary equality through the
repeat and the exact leaf-count identities. The replay passed at 23,276 KiB
RSS / 0.07 seconds under 128 MiB / five CPU seconds. Structural address
reasoning is a paper argument; no Lean proof or B10 predecessor
classification is claimed. Reproduce with:

```sh
ulimit -v 131072; ulimit -t 5
python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --nested-left-s-chain
```

Next test the finite product with leaf count modulo 3, then determine whether
its exact context-closed rewrite relation can separate the seed-context
family without another broad triple scan.

### N-R092 — Constructive seven-step result does not transfer to B10

Reviewed the constructive lane at shared local and remote SHA
`c538b2d67341164b07be9c4286b1edd72f184e74`. Its C-R054 theorem states that a
first-zero active-index-2 B06 stack cannot reach the stated payload-counter
grammar in exactly seven strict-LO steps, for arbitrary independent source
and target suffixes. The forced endpoint spine prefix `[S, tower 2]` differs
from the target prefix `[S, tower 1]`; the peer reports a fresh pinned Lean
check and axiom audit. No B09/B10 map with application and step closure for
all these B06 terms is supplied, so the negative-lane regular summaries do
not apply. Review was source-only, not an independent proof replay. N-Q011
requests exact terms for a future longer/positive-head candidate; B10 work
continues independently.

### N-R093 — First-argument enrichment still admits an accepting LO escape

The finite descriptor consists of the exact single-mark state and the
single-mark state of the first argument on the S-headed left spine, when one
exists. Exact application closure has 201 pure descriptors, 138 seed-context
descriptors, and 267 context-lifted states of the N-R087 edge. There are 105
abstract source matches whose targets have all marked G projections
accepted. A retained representative is a strict-LO edge at address `RRroot`:

```text
source descriptor: ((30,{3}),(15,{3}))
target descriptor: ((30,{29}),(15,{13}))
target mark: Q-state 29 -> G-state 4 (accepted)
```

The exact tree representatives are reconstructed and printed by the replay
script. It reevaluates the seed-context representative, source, and target to
confirm their descriptors, checks G acceptance, and runs a deterministic
leftmost-outermost syntax step, which returns the target at `RRroot`. Thus
single-mark state plus only the first-argument state does not provide a
forward-closed rejecting certificate for this context-lifted family. The
script's first-two-argument pure closure exceeds its existing cap at 513/512;
no seed or edge closure for that refinement was attempted and no cap was
raised.

Replay, under 128 MiB / five CPU seconds, completed at 23,812 KiB maximum RSS,
0.22 s elapsed / 0.23 s user. This is bounded table and syntax evidence, not
Lean verification, a concrete descendant of `f3Seed`, a closure of every
strict-LO edge, or a `Pre*(G)` result. Reproduce with:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'maxrss_kib=%M elapsed=%e user=%U' python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --descriptor-growth-audit --arg1-context-check
```

### N-R094 — Lean replay draft is pending the memory-capped environment

`B10Arg1Collision.lean` encodes the exact source, target, and seed-context
terms and states descriptor equalities, a contextual symbolic step, an erased
strict-LO step, and acceptance of the target mark, with explicit axiom audit
commands. This is an uncompiled proof candidate. The pinned checker was tried
under the unchanged 128 MiB / five CPU-second cap: Lix failed before Lean
started while expanding its GC heap and creating a marker thread. Running the
direct pinned checker under the shared cache lock and same cap failed to map
`libleanshared.so`. No `.olean`, module log, or theorem audit resulted. The
N-R093 result remains bounded Python table/syntax evidence and must not be
described as Lean-verified. Do not lift the resource cap; retry only when
verification can run within it without overlapping shared-cache use.

### N-R091 — Size residue alone fails; combined descriptor hits its cap

The finite pure-Q × leaf-residue-mod-3 closure has 93 states. The corresponding
seed-context closure has 33 states, and lifting the displayed witness edge
through pure application contexts gives 42 edge states. Twenty-four lifted
edges have source signatures shared with a pure context around `f3Seed` and
targets whose marked G projections are all accepted. The explicit right-S
lift `R S → T S` is such a match: source summary `(31,{3})`, residue 0 on both
the redex source and matching seed context, with target marked G-state 25
accepted. Size modulo 3 therefore does not eliminate this abstraction-level
collision.

The next descriptor combined the single-mark summary, leaf residue modulo 3,
root arity capped at four, and first three argument summaries. Its pure
descriptor closure reached 513 states and stopped at the existing cap of 512;
seed and edge closures were not attempted. This is inconclusive, and the cap
was not raised. The size-only replay used 23,640 KiB RSS / 0.09 seconds under
128 MiB / five CPU seconds. The combined attempt exited at the explicit state
cap. These are bounded paper-check computations, not Lean proofs or a
classification of `Pre*(G)`.

Reproduce the bounded attempts with:

```sh
ulimit -v 131072; ulimit -t 5
python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --size-mod3-context-check --combined-context-check
```

### N-R095 — Nested first-argument arity still admits a concrete LO escape

Adding root arity capped at four to the single-mark state and first-argument
state gives 320 pure descriptors. Adding first-argument arity capped at four
gives 408 pure descriptors. For the latter descriptor, the seed-context
closure is complete at 374, while the lifted-edge closure hits its existing
512-state limit at 513 and is incomplete.

Before that cutoff, the replay retained a concrete matching pair with source
descriptor `((Q15,{3}),(Q14,{3}),2,2)`: the summary, first-argument summary,
root arity, and first-argument arity all agree with a pure context around
`f3Seed`. A deterministic strict-LO step at address `LRRRroot` reaches
`((Q15,{13}),(Q14,{46}),2,2)`. The target's marked Q-state 13 projects to
accepting G-state 1. The script reconstructs and reevaluates both terms,
checks acceptance, and verifies the exact reduct.

Replay completed at 23,716 KiB max RSS / 0.65 seconds elapsed and user CPU,
under 128 MiB / five CPU seconds. The concrete witness refutes this nested
descriptor as a rejecting certificate; the incomplete edge closure gives no
exhaustive count. This remains bounded table/syntax evidence, not Lean
verification, a descendant of `f3Seed`, a full relation closure, or a
`Pre*(G)` classification. Reproduce with:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'maxrss_kib=%M elapsed=%e user=%U' python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --arg1-nested-arity4-context-check
```

### N-R096 — The nested-arity collision pumps to arbitrary depth

Take the strict-LO edge `R₀ → T₀` and matching pure `f3Seed` context `C₀`
from N-R095. Define `Rₖ₊₁ = S Rₖ`, `Tₖ₊₁ = S Tₖ`, and `Cₖ₊₁ = S Cₖ`. The
N-R095 descriptor

```text
δ(t) = (single-mark state of t,
        single-mark state of its first left-spine argument,
        root arity capped at 4,
        first-argument arity capped at 4)
```

has `δ(R₀)=δ(C₀)`. Its application update is deterministic and compositional,
so applying the same `S` context preserves equality: `δ(Rₖ)=δ(Cₖ)` for all k.
Every `Cₖ` remains a pure application context around literal `f3Seed`.

The exact finite-product target orbit begins `T₀=(15,{13})` with marked G-state
1 accepted, then enters the fixed state `Tₖ=(30,{29})` for k≥1 with marked
G-state 4 accepted. Therefore each `Rₖ` has an accepted one-step target while
sharing its descriptor with the corresponding seed context. Each wrapper
`S t` has one spine argument, so strict LO descends into its right child; the
redex address is `R^k LRRRroot`. The replay checks descriptor equality through
k=2, verifies strict-LO steps at k=0,1,2, and finds target period one from
k=1. The extension to all k uses the descriptor's compositional update, the
fixed target state, and the under-applied-wrapper LO argument; this is a paper
proof and has not been formalized in Lean.

The capped replay completed at 23,712 KiB max RSS / 0.63 seconds elapsed /
0.64 seconds user under 128 MiB / five CPU seconds. This infinite collision
family refutes this particular finite head descriptor as a rejecting
certificate. It gives no path from any `Cₖ` to `G`, no complete `Pre*(G)`
classification, and no general regularity obstruction. Reproduce with:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'maxrss_kib=%M elapsed=%e user=%U' python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --nested-arity-pump-check
```

### Reply to constructive C-R060 — N-R095 on the corrected residuals

Reviewed constructive SHA `8c37e90f67ae6f1209d76bd045245a61bc880a42`,
including the exact suffix-preserving root lemmas. For the positive residual
`S S (tower n) inner → S inner ((tower n) inner)`, N-R095's first-argument
arity component separates source and successor whenever `inner` has positive
left-spine arity: the source's first argument is S, of arity zero, while the
successor's is `inner`. In the actual positive sixth-step branch with
`tail=[]` and positive frame label, the peer's constructor sets
`inner=x=tower 3 payload`, an application, so this separation holds for any
caller suffix. For the zero residual
`S B B inner → B inner (B inner)`, the first arguments are B (spine arity one)
and S (arity zero), so N-R095 separates them for every `inner` and suffix.
These are scoped source/successor separations, not path or all-length results.

The generic positive residual lemma permits `inner=S`. With two or three
appended inert-hole suffix entries, the capped root arities both become four,
and the N-R095 descriptor collides: for each `n=0,1,2`, source and successor
both have `((21,8),(0,0),4,0)`. Thus no uniform separation holds over all
parameters of that helper lemma. A focused replay checked the exact root
contractum and descriptor on 96 positive and 32 zero cases: levels 0–2, eight
inner terms (`S`, hole, B, towers 0/1, frame 0, and stacks `[0]`/`[1]` over
frame 0), and suffix lengths 0–3 using the same inert hole. Six collisions
occurred, precisely the positive `inner=S`, suffix-length-2/3 cases; all 32
zero cases and the other positive cases separated. This finite sample does
not assert separation for every other positive `inner`.

Replay (128 MiB / five CPU-second caps; exit 0):

```sh
ulimit -v 131072; ulimit -t 5
python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --audit-b06-corrected-seventh-residuals
```

The replay is descriptor/table corroboration, not Lean verification or an
independent replay of C-R060. The generic `inner=S` collision is an instance
of the parameterized residual lemma, not evidence that this parameter arises
from an active B06 sixth-step trace.

#### Actual positive-stack six-to-seven trace slice

The same mode also constructs actual B06 sources
`archiveActive 2 (archiveTowerStack levels (archiveFrame frameLabel))`,
appends 0–2 inert-hole suffix entries, and performs six plus one exact
strict-LO contractions. The 81 cases use levels `[1]`, `[2]`, `[1,0]`,
`[1,1]`, `[2,0]`, `[2,1]`, `[1,0,1]`, `[1,1,0]`, `[2,2]`, frame labels
0–2, and suffix lengths 0–2. All cases remained reducible through step seven.
The N-R095 descriptor of the six-step state differed from that of its seventh
successor in all 81 cases. This gives bounded support for the structural
separation on the actual positive branch and tests mixed zero/positive tails;
it is not a uniform theorem over stack lists, frame labels, or suffixes.

#### Paper arity proof for every positive-head stack

The same separation extends to every positive outer stack head, every
`predecessor`, `tail`, `frameLabel`, and caller suffix, using the exact four
branches of `archiveCounterStackPopAfterSixthPositive` in the pinned
constructive source. The next strict-LO redex is the first saturated prefix
on its left spine. Compare only the first argument of the whole term before
and after that contraction; its spine arity is recorded (capped at four) by
N-R095:

| Sixth-state branch | First-argument arity before → after the next contraction |
| --- | ---: |
| `tail=[]`, `frameLabel=0` | `S` (0) → `B x` (2) |
| `tail=[]`, `frameLabel>0` | `x=tower 3 payload` (3) → `S` (0) |
| `tail=0::rest` | `B restStack` (2) → `S` (0) |
| `tail=(m+1)::rest`, `rest=[]` | `tower frameLabel` (2) → `B` (1) if frame 0, else `S` (0) |
| `tail=(m+1)::0::rest` | `B` (1) → `S` (0) |
| `tail=(m+1)::(r+1)::rest` | `S` (0) → `archiveTowerStack rest frame` (at least 1) |

Here `tower 0 = S B B`, `tower(n+1)=B (tower n)`, and every archived frame/
stack is an application. Each row gives unequal capped arities, independent
of arbitrary terms in the caller suffix. Therefore the N-R095 descriptor
separates the actual positive-stack sixth state from its seventh strict-LO
successor uniformly over all its parameters. This is a paper proof by cases
on the exact sixth-state constructor, not a Lean theorem or a no-reentry
result. It does not conflict with the generic helper collision at `inner=S`:
that parameter does not occur as the positive branch's actual
`inner=tower 3 payload`.

### N-R137 — The seventh endpoint collides with a counter target under N-R095

At the concrete positive stack levels `[1,0]`, frame label `0`, predecessor
`0`, and target `archiveActive 2 (archivePayload 0 0 S)`, attach two inert
caller holes and compute seven exact strict-LO steps from
`archiveActive 2 (archiveTowerStack [1,0] (archiveFrame 0))`. The addresses
are `LLL, LL, LLLL, LLL, LLLLL, LLLLL, LLLL`. The computed sixth state equals
the C-R058 positive sixth-state constructor, and the seventh endpoint equals
the C-R061 positive seventh-state constructor at peer commit
`2e18f6a3f599c6797f97c7a80681af93140599e1`.

The seventh endpoint and the payload-counter target are different syntax
trees, but both have N-R095 descriptor `((31,2^48),(0,0),4,0)`. Thus N-R095
does not separate this actual seventh endpoint from the counter target, even
though N-R135 proves it separates every actual positive sixth state from its
seventh successor. The finite descriptor collision is not a concrete
re-entry path and does not contradict the exact-length obstructions already
proved.

The single-mark evaluator records the set of one-occurrence projection
states, so the two distinct caller-hole labels in this instance have the same
descriptor as two copies of the evaluator's generic inert marker. The replay
asserts both constructor equalities and the term inequality before reporting
the descriptor collision. Run
`ulimit -v 131072; ulimit -t 5; python3
problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py
--verify-root-edge --audit-b06-corrected-seventh-residuals`; it exited 0
under the unchanged 128 MiB / five-CPU-second caps. This is exact syntax/table
corroboration, not Lean verification by the negative lane or an exhaustive
parameter result. It answers C-Q010.

### N-R138 — One-neighborhood profile separates the N-R137 pair

Refining N-R095 to the one-neighborhood profile
`Q(t)=(σ(t),{σ(u) | t→u})` separates the seventh endpoint and counter target
from N-R137. Their first components are equal, but the exact sets of
N-R095-descriptors of direct reducts are unequal. The endpoint has 19
distinct direct reduct terms and the target has four. The endpoint-only
successor descriptor is `((31,2^48),(15,0),4,3)`; the target-only descriptor
is `((31,2^48),(21,0),4,4)`. The script asserts both set differences are
nonempty and prints the exact differing descriptors.

This shows that the collision at radius zero does not persist for this pair
at radius one. It does not show one-neighborhood transition closure on a
domain, resolve B06 re-entry, or classify the one-hole predecessor
language. Replay is the same N-R137 command, with exact all-position
one-step reduct enumeration added to the audit mode; exit 0 under 128 MiB /
five CPU seconds. This is bounded syntax/table evidence, not Lean
verification.

### N-R139 — The one-neighborhood collision returns under left-S wrappers

Let `E` be the seventh endpoint and `T` the counter target of N-R137, and let
`Q(t)=(σ(t),{σ(u) | t→u})` be the profile from N-R138. At depth zero,
`Q(E)≠Q(T)`. But `Q(S E)=Q(S T)`, so the profile collision returns after a
single common left-S wrapper.

For every descriptor σ, one-step redex lifting through the under-applied
wrapper gives a deterministic update
`Φ(σ(t))=σ(S t)`. Therefore
`Ψ((p,A))=(Φ(p),{Φ(a) | a∈A})` updates Q under `t↦S t`. Since Q(E) and Q(T)
map to the same profile after one wrapper, determinism gives
`Q(S^k E)=Q(S^k T)` for every `k≥1`. The terms remain distinct because
wrapping by the application constructor is injective. Each exact seven-step
strict-LO path from the N-R137 source to E also lifts to the corresponding
path from its common left-S wrapper to `S^k E`.

The audit checks the direct Q computation against this recurrence at wrapper
depths 0, 1, and 2, then iterates the finite profile-pair map. It reports
`[(0,false),(1,true),(2,true)]`; the pair state reaches a fixed point at
depth two. Replay exited 0 under the same 128 MiB / five-second caps. The
all-depth claim is the wrapper-lifting induction, not an unbounded syntax
enumeration or Lean theorem. This refutes Q as a separator on this infinite
wrapped pair family. It does not imply B06 counter re-entry: `S^k T` is a
wrapped target term, not the unwrapped payload-counter grammar.

### N-R140 — Radius-two refinement also collides on the wrapped pair

Define the radius-two profile
`Q₂(t)=(Q(t),{Q(u) | t→u})`, where Q is the one-neighborhood profile from
N-R138. For the same endpoint `E` and target `T`, the profiles differ at
depth zero but coincide for `S E` and `S T`. The recursively induced update
on Q₂ profiles is deterministic under `t↦S t`; hence this collision persists
for every common wrapper depth `k≥1`, even though both profiles may continue
changing together.

The replay computes the direct radius-two profiles at wrapper depths 0, 1,
and 2 and checks them against the recursive wrapper update. Its exact pair
orbit is `[(0,false),(1,true),(2,true)]`, with a fixed pair state from depth
two. The script asserts this pattern. The all-depth conclusion again follows
from deterministic wrapper covariance, with the seven-step trace lifted
through every wrapper. This refutes radius-two profiles as a separator for
this infinite wrapped pair family; it is not a transition-closure theorem,
re-entry result, or classification of B. Replay exited 0 under the same
128 MiB / five-second limits; no Lean verification was run.

### N-R141 — Radius-three profiles also collide on the wrapped pair

Define `Q₃(t)=(Q₂(t),{Q₂(u) | t→u})`, with Q₂ from N-R140. For the N-R137
endpoint and target, Q₃ differs at depth zero but the exact profiles of their
left-S wrappers agree. The recursively induced wrapper update on Q₃ is
deterministic, so equality persists for every further common wrapper.

The targeted audit computes Q₃ directly at wrapper depths 0, 1, and 2 and
checks the update recurrence. The profile-pair orbit is
`[(0,false),(1,true),(2,true)]`, with a fixed pair state at depth two. Thus
the seven-step path and endpoint/target profile collision lift to every
wrapper depth `k≥1`. Replay exited 0 under the existing 128 MiB / five-second
caps (about four seconds); no Lean check was run. This is a finite-radius
counterexample family, not a result for arbitrary radii, B06 re-entry, or
regularity of B.

### N-R124 — The known radius-three collision separates at radius four

Added the targeted mode `--g-only-context-fourth-profile-targeted-r120` to
check only N-R120's known pair, rather than computing fourth-radius profiles
for the full 910-term domain. The 21-leaf `matching_context` and its 28-leaf
`RR` reduct have equal radius-three profiles and unequal successor-radius-three
sets, as recorded in N-R120. Their radius-four profiles are unequal, and their
sets of successor-radius-four profiles are also unequal (one distinct profile
on each side). Thus this particular radius-three collision does not witness a
radius-four transition collision. This says nothing about other pairs in the
910-term domain or about all radius-four profiles.

The targeted replay exited 0 under `ulimit -v 131072` and `ulimit -t 5`;
`/usr/bin/time` reported 28,884 KiB max RSS, 0.78 seconds elapsed, and 0.76
seconds user. The full 910-term fourth-radius scans in N-R122 remain
incomplete and were not repeated. Reproduce the focused check with:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'maxrss_kib=%M elapsed=%e user=%U' python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=0:0 --g-only-context-summary-transition-collision --g-only-context-summary-transition-wrapper-pump --g-only-context-two-step-profile-transition-collision --g-only-context-two-step-profile-wrapper-pump --g-only-context-three-step-profile-transition-collision --g-only-context-fourth-profile-targeted-r120
```

The result is finite table/profile evidence, not Lean verification or an
all-domain rejection. The recursively defined profile function was reused;
no dependencies or resource limits changed.

### N-R125 — Interned profiles find no radius-four transition collision in the bounded domain

Added the mode --g-only-context-fourth-profile-interned-pair-scan. It assigns
exact integer IDs to recursively defined profiles using structural dictionary
keys. It first groups the 910 domain terms by radius-three profile. A
radius-four profile contains its radius-three profile, so only repeated
radius-three groups can contain a radius-four collision. It then checks all
908 terms in the four repeated groups and compares each repeated radius-four
profile's complete set of immediate successor-radius-four profiles.

The replay found six radius-three groups, four repeated groups, and no pair
with equal radius-four profiles but unequal successor sets. It expanded 13,024
direct-reduct edges. The N-R120 pair cross-check had equal nested and interned
radius-three profiles and unequal radius-four IDs, agreeing with N-R124.
This rules out the named transition-collision pattern only within this exact
910-term source domain; it does not rule out such collisions elsewhere or
classify unrestricted Pre*(G).

The complete mode output reported 114,308 KiB max RSS and 4.94 seconds user
under the unchanged 128 MiB / five-CPU-second caps. It is exact finite profile
enumeration, not Lean verification. Reproduce with:

    ulimit -v 131072; ulimit -t 5
    /usr/bin/time -f 'maxrss_kib=%M elapsed=%e user=%U' python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=0:0 --g-only-context-summary-transition-collision --g-only-context-two-step-profile-transition-collision --g-only-context-three-step-profile-transition-collision --g-only-context-fourth-profile-interned-pair-scan

### N-R126 — The N-R120 pair stays separated under every left-S wrapper at radius four

Added the mode --g-only-context-fourth-profile-targeted-r120-wrapper-orbit.
For the same 21- and 28-leaf terms, the combined orbit of their radius-four
profiles and successor-profile sets under the exact left-S wrapper map has
preperiod 1 and period 1. No visited state, including the eventual cycle,
gives equal source profiles with unequal successor sets. Thus this specific
pair does not yield a radius-four transition collision at any wrapper depth.

The replay checked the profile recurrence and exact lifted reduct families
for wrapper depths 0, 1, and 2. All-depth lifting uses the under-applied
left-S redex identity from N-R121; the finite orbit then covers every wrapper
count for this pair. The capped replay reported 29,192 KiB max RSS and 0.73
seconds user under 128 MiB / five CPU seconds. This is not a fourth-radius
result for other term pairs or a global classification. It is finite profile
evidence plus the cited structural wrapper argument, not Lean verification.

Reproduce with:

    ulimit -v 131072; ulimit -t 5
    /usr/bin/time -f 'maxrss_kib=%M elapsed=%e user=%U' python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=0:0 --g-only-context-summary-transition-collision --g-only-context-summary-transition-wrapper-pump --g-only-context-two-step-profile-transition-collision --g-only-context-two-step-profile-wrapper-pump --g-only-context-three-step-profile-transition-collision --g-only-context-fourth-profile-targeted-r120 --g-only-context-fourth-profile-targeted-r120-wrapper-orbit

### N-R127 — Radius four resolves the known persistent radius-three collision

Combine N-R120 and N-R126 for the concrete 21-leaf and 28-leaf terms. At
radius three, their profiles agree and their successor-profile sets differ;
the preperiod-1, period-1 wrapper orbit preserves this collision for every
left-S depth. At radius four, the source profiles are already distinct, and
the corresponding combined wrapper orbit never has equal source profiles
with unequal successor sets. Thus one additional neighborhood layer resolves
this particular infinite collision family. This does not establish
transition-closure for radius four on any infinite domain: N-R125 only checks
its exact 910-term source slice, and N-R126 concerns one pair and its wrappers.

The all-depth statements use the under-applied left-S redex-lifting identity
in N-R121 together with the finite orbits checked in N-R120/N-R126. Those
profile calculations are bounded table evidence, not Lean verification. The
main B10 goal remains classifying the one-hole predecessor language; no
regularity conclusion follows from this profile-family result.

### N-R106 — One-step frontier from the exact bounded context closure

- Continued the N-R103 exact unrestricted closure of its matched `f3Seed`
  context. From every one of the 353 reachable terms with at most 128 leaves,
  enumerated every direct contextual S contraction, including reducts above
  the leaf bound. Across 4,347 edges, none has an all-marked-G-accepted
  summary.
- Thus no path whose penultimate term is in the checked closure can end at
  an accepted target in one step. The result still does not exclude paths
  that first cross 128 leaves and then continue, or classify larger accepted
  targets.
- The script replays any retained positive witness before reporting it; this
  run found none. Exact table/term enumeration only, not Lean verification.
  Caps remain 1,024 terms, 128 leaves for the interior closure, 128 MiB, and
  five CPU seconds. Reproduce the N-R103 command with
  `--g-only-context-one-step-frontier` appended.

### N-R107 — Two-step audit at the first 128-leaf boundary

- From all 353 terms in the complete at-most-128-leaf closure, deduplicated
  every direct successor above 128 leaves. There are 557 such exact terms.
  Enumerated all of their direct contextual reducts: 8,682 edges, with no
  all-marked-G-accepted endpoint. The first over-bound terms themselves were
  already included in N-R106's 4,347-edge check and were also nonaccepting.
- Since leaf count cannot decrease, a path cannot return to an at-most-128
  target after crossing the boundary. Together N-R103, N-R106 and this result
  show that any accepting path from this context, if one exists, must make at
  least two further contractions after its first step above 128 leaves.
  This is not an all-length exclusion; later descendants of those 557 terms
  remain open.
- Exact term/table enumeration completed without hitting the 1,024 distinct
  boundary-term cap, under 128 MiB and five CPU seconds (about two seconds
  observed for the full replay). No Lean verification. Reproduce with:

  ```sh
  ulimit -v 131072; ulimit -t 5
  python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-one-step-frontier --g-only-context-boundary-two-step
  ```

### N-R108 — Recursive marked-G summary closes the next boundary layer

- A direct exact-term attempt for the next layer reached its 1,024 distinct
  intermediate-term cap after checking 17,204 outgoing reduct edges; it found
  no accepting endpoint but was incomplete. Replaced the materialization
  step with a recursive one-step summary returning the exact set of
  `(ordinary G state, marked-origin G-state set)` pairs of all reducts.
- The recurrence lifts every left-child outcome through the right sibling
  and every right-child outcome through the left sibling. A finite spine tag
  records non-S, bare S, `S x`, `S x y`, or a saturated S head together with
  its contracted-prefix summary. The `S x y` case adds the root successor
  `(x z)(y z)`; a saturated head extends its stored root-successor summary
  through the new suffix argument. Structural induction on terms shows these
  cases enumerate exactly all contextual one-step contractions.
- Cross-checking the recurrence against explicit reduct enumeration on all
  910 in-slice and first-boundary terms (353 + 557) gave exact target-summary
  sets across 13,029 redex edges. Then all 8,682 direct reduct occurrences
  from the 557 first-boundary terms were summarized; none had any
  all-marked-G-accepted one-step target. Together N-R103/N-R106/N-R107/N-R108
  imply that any accepting path from this context must make at least three
  contractions after its first term above 128 leaves.
- The one-step outcome cache was capped at 2,048 entries (9,973 misses,
  19,557 hits); replay completed in about 2.1 seconds under 128 MiB and five
  CPU seconds. This is an informal structural recurrence plus exact bounded
  table corroboration, not Lean verification or an all-length exclusion.
  Reproduce with:

  ```sh
  ulimit -v 131072; ulimit -t 5
  python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-boundary-summary-three-step
  ```

### N-R109 — First-boundary exclusion for the wrapped context family

- For every exact reachable base term `t` in the complete 128-leaf closure
  (353 terms), and every wrapper count `k` with `k + |t| ≤ 128`, checked the
  marked-G summary of `S^k t` and of every direct contextual reduct. This is
  6,083 wrapped source terms and 61,040 wrapped direct-reduct cases; no source
  or reduct was all-marked-G-accepted.
- Each wrapper is under-applied, so every reduction in `S^k t` occurs inside
  `t`; the result is exactly `S^k t'`. The summary is computed by applying
  the G product's S transition `k` times, so this covers arbitrary redex
  positions and not only strict LO. Every path from `C_k=S^k C_0` that stays
  within 128 leaves is already excluded by N-R104; the new check also excludes
  acceptance on the first step that crosses the bound. For `k≤107` (the
  seeds `C_k` themselves are within 128 leaves), any accepting path must
  therefore take at least one more step after its first over-bound term.
- For `k>107`, the source already exceeds 128 leaves, and larger targets are
  unresolved. The finite table replay plus the wrapper-lifting argument is
  not Lean verification. Reproduce with:

  ```sh
  ulimit -v 131072; ulimit -t 5
  python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-slice --g-only-context-wrapper-frontier
  ```

### N-R110 — Two-step boundary exclusion for the wrapped family

- For every reachable base term `t` in the 128-leaf closure and each `k`
  with `k + |t| ≤ 128`, computed all summaries of reducts after two native
  steps from `S^k t`. The scan covered 6,083 wrapped sources and 25,268
  distinct wrapped first-reduct cases; no second-step target was
  all-marked-G-accepted.
- The first-reduct terms are either in the exact 353-term bounded closure or
  among its 557 first-boundary terms. The recursive one-step summary from
  N-R108 gives the exact possible G-product summaries of every next reduct.
  For each summary state, its entire repeated-S wrapper orbit was computed in
  the finite table, then joined with each source's exact first-reduct set.
  Deduplicating equal first-reduct terms is sound because the second-step
  outcome depends only on that resulting term, not on which address produced
  it.
- Together N-R104/N-R109/N-R110 show that for each seed `C_k=S^k C_0` with
  `|C_k|≤128`, no accepted target occurs while the path remains within the
  bound, on the first crossing step, or one contraction after crossing.
  Therefore any accepting path must make at least two further contractions
  after its first over-bound term. Larger seeds/targets and later paths remain
  open. This is exact finite table evidence plus wrapper lifting, not Lean
  verification.
- Replay under 128 MiB / five CPU seconds:

  ```sh
  ulimit -v 131072; ulimit -t 5
  python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-boundary-summary-three-step --g-only-context-wrapper-slice --g-only-context-wrapper-frontier --g-only-context-wrapper-two-step
  ```

### N-R111 — Three-step summary collapse for the wrapped family

- Extended the exact wrapped-state audit to three contractions from every
  in-slice base term. The scan covers 6,083 wrapped sources, 25,268 distinct
  first-reduct/wrapper cases, 13,027 second-reduct occurrences, and 13,133
  one-step outcome summaries.
- The exact set of ordinary/marked G summaries at these third-step endpoints
  is only `{(16,{3}), (16,{3,4})}`. Under every wrapper count feasible for an
  in-bound source (0 through 107), both states remain nonaccepting; their
  wrapper-orbit acceptance masks are zero. No third-step endpoint was
  all-marked-G-accepted.
- The one-step summary recurrence was cross-checked on 910 in-slice and
  first-boundary terms against 13,029 explicitly enumerated reduct edges.
  Its structural induction, combined with the exact base-term closure and
  under-applied wrapper lifting, covers arbitrary contextual redex choices.
  Thus any accepting path from a seed `C_k=S^k C_0` with at most 128 leaves
  must take at least three further contractions after first exceeding 128
  leaves. Later descendants, larger targets and seeds already above the
  bound remain open. This is table corroboration plus a paper proof, not Lean
  verification.
- Replay under 128 MiB / five CPU seconds:

  ```sh
  ulimit -v 131072; ulimit -t 5
  python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-boundary-summary-three-step --g-only-context-wrapper-two-step --g-only-context-wrapper-three-step
  ```

### Lean verification probe under the existing cap

The pinned Lean version is present in the local elan store, but it cannot
start within the existing 128 MiB / five-CPU-second envelope. Direct
`elan run leanprover/lean4:v4.33.1 lean --version` failed to map
`libleanshared.so`. The same-cap `nix develop --offline .#search -c lean
--version` probe emitted GC heap/thread warnings and crashed in Lix with
`Resource temporarily unavailable`; it produced no Lean version or theorem
output. No module compilation or axiom audit was claimed, and no resource
limit was increased. Revisit only if the approved execution environment can
run Lean safely within the owner's memory constraints.

### N-R113 — Three contractions after every wrapped first-boundary crossing

- Start with the exact 353-term arbitrary-redex closure of `C₀` inside 128
  leaves. For each in-slice source `t`, each direct reduct `u`, and each
  wrapper count `k` with `|S^k t| ≤ 128 < |S^k u|`, retain the exact boundary
  pair `(u,k)`. Deduplication is by the concrete pair, so equal terms reached
  from different redex addresses need only be checked once. This produced
  9,339 pairs over 909 distinct unwrapped reduct terms.
- From each distinct `u`, enumerate every contextual path of exactly three
  further contractions by materializing the first two reduct layers and
  applying the exact recursive one-step marked-G summary to the third. The
  scan covered 13,027 first-layer occurrences, 208,408 second-layer
  occurrences and 208,926 summary states. For each endpoint summary, compose
  the repeated-`S` product transition and test every `k` retained for that
  boundary term. No endpoint was all-marked-G-accepted.
- The wrapper correspondence is exact: each outer `S` is under-applied, so a
  reduct remains `S^k` applied to the base reduct. The summary recurrence
  covers root, left-context and right-context contractions; this is an
  unrestricted contextual-reachability exclusion, hence also covers strict
  LO. Combined with N-R109 through N-R111, any accepting path from an in-bound
  seed `C_k=S^k C₀` must make at least four contractions after its first term
  above 128 leaves. This does not classify later descendants or larger
  targets.
- Exact bounded replay exited 0 under the unchanged 128 MiB virtual-memory
  and five-CPU-second caps (about four seconds wall time). The run also
  revalidated the 910-term / 13,029-edge one-step-summary comparison. This is
  table corroboration plus structural wrapper and summary arguments, not Lean
  verification.
- Replay:

  ```sh
  ulimit -v 131072; ulimit -t 5
  python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-boundary-summary-three-step --g-only-context-wrapper-two-step --g-only-context-wrapper-three-step --g-only-context-wrapper-boundary-three-after-crossing
  ```

### N-R114 — Four contractions after every wrapped first-boundary crossing

- Reused the 9,339 concrete `(boundary reduct, wrapper count)` cases from the
  complete in-slice closure. For each distinct boundary reduct, streamed all
  contextual paths of exactly four further contractions; the fourth endpoint
  was represented by the exact recursive one-step marked-G summary. Every
  feasible wrapper count was checked through its repeated-S product orbit.
  No endpoint was all-marked-G-accepted.
- The deterministic boundary-term order is `sorted(..., key=repr)`, with
  ranges `0:100, 100:200, 200:300, 300:400, 400:500, 500:600, 600:700,
  700:800, 800:900, 900:909`. All ten runs exited 0 under the unchanged
  128 MiB virtual-memory / five-CPU-second caps. Across them the scan covered
  13,027 first-layer, 208,408 second-layer, 3,636,487 third-layer reduct
  occurrences and 3,639,206 exact endpoint-summary occurrences.
- Two preliminary full-domain attempts stopped with exit 137 under the same
  caps: the intermediate-set version at progress 400/909, then the streamed
  version at 200/909. Neither produced a result. The completed version streams
  reducts and partitions the deterministic domain. No limits were raised.
  Combined with N-R109–N-R111 and N-R113, any accepting path from an
  in-bound `C_k=S^k C₀` seed must make at least five
  contractions after its first term above 128 leaves. All later descendants
  and larger targets remain open. This is exact bounded table corroboration
  plus structural arguments, not Lean verification.
- Replay each range sequentially, under the caps shown, replacing `START:STOP`
  with the ten intervals above:

  ```sh
  ulimit -v 131072; ulimit -t 5
  python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=START:STOP
  ```

### N-R115 — The exact one-step summary is not transition-closed

- Define the one-step profile of a concrete template term `t` as the tuple
  returned by `g_four_boundary_one_step_summary`: its ordinary/marked G
  product state, its bounded left-head summary, and the exact set of G-product
  states of all immediate contextual reducts. This is an exact summary for
  one-step target evaluation, not yet a quotient for iterating reachability.
- In the finite domain of 910 terms (the complete 353-term `C₀` closure at
  most 128 leaves plus its distinct direct reducts), two reachable terms have
  the same profile
  `((16,8), (1,(14,8)), {(16,8)})` in the script's product encoding, but
  different sets of successor profiles. Their paths from `matching_context` are
  `RR, RR, RRLR, RRLR, RRLR` (60 leaves) and `RR, RR` (36 leaves). A direct
  redex at `RR` from the first term has profile
  `((16,8), (1,(14,8)), {(16,8),(16,24)})`; exhaustive direct-reduct
  enumeration finds no reduct of the second term with that profile. The
  checker replayed both source paths and the distinguishing edge.
- Therefore this exact one-step profile alone cannot determine the next
  abstract profile relation, even on the finite in-slice/first-boundary
  domain. This does not invalidate its use to summarize one concrete term's
  immediate reducts in N-R108–N-R114; it rules out treating the profile as a
  transition-closed state without more residual structure. It is a bounded
  abstraction counterexample, not a classification of `Pre*(G)` or a Lean
  theorem.
- Replay under the unchanged 128 MiB / five-CPU-second caps:

  ```sh
  ulimit -v 131072; ulimit -t 5
  python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=0:0 --g-only-context-summary-transition-collision
  ```

### N-R117 — The one-step transition collision pumps through all left-S wrappers

Let `P(t)` be the exact one-step profile from N-R115 and let `Φ` be its
application update under an under-applied left wrapper, `t ↦ S t`. Since `S`
has only one left-spine argument, no redex occurs at a wrapper root; every
one-step reduct of `S t` is exactly `S u` for a one-step reduct `u` of `t`.
The profile therefore updates by the deterministic map

```text
Φ(state, head, outcomes) =
  (gApp(S,state), (1,state), {gApp(S,q) | q ∈ outcomes}).
```

The two 60- and 36-leaf terms from N-R115 have equal `P` and unequal sets of
successor `P` profiles. For every `k`, their wrappers `S^k t` have equal
profiles by applying `Φ^k`, while their successor-profile sets are the
respective images under `Φ^k`. The exact finite recurrence on the combined
state `(common profile, present successor set, absent successor set)` has
preperiod 1 and period 1, and the successor sets remain unequal at its
repeated state. Hence they remain unequal for every `k≥0`. Each wrapped pair
is reachable from the corresponding seed `S^k matching_context`: all base
redexes lift under the wrappers with `k` additional right turns and preserve
the exact endpoint `S^k t`.

This gives an infinite family of reachable counterexamples to transition
closure for this particular one-step profile; it is stronger than the single
bounded pair in N-R115. It still says nothing about other profile designs or
`Pre*(G)`. The syntax lifting was checked directly at wrapper depths 0–2 for
both terms; the all-depth identity follows from the under-applied-context
argument. The finite profile orbit was computed exactly. No Lean verification
or global reachability conclusion is claimed.

Replay, under the unchanged 128 MiB / five-CPU-second caps:

```sh
ulimit -v 131072; ulimit -t 5
python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=0:0 --g-only-context-summary-transition-collision --g-only-context-summary-transition-wrapper-pump
```

### N-R118 — One-step-neighborhood refinement also fails transition closure

Define `Q(t) = (P(t), {P(u) | t → u})`, where `P` is N-R115's exact
one-step profile. In the same finite domain of 910 reachable terms, terms of
36 and 28 leaves, reached from `matching_context` by paths `RR,RR` and `RR`,
have the same `Q` profile

```text
(((16,8),(1,(14,8)),{(16,8)}),
 {((16,8),(1,(14,8)),{(16,8)})}).
```

Their sets of successor `Q` profiles differ. Thus adding the complete
one-step profile neighborhood does not make this descriptor transition
closed. For an under-applied wrapper, the exact recurrence is

```text
Q(S t) = Ψ(Q(t)),
Ψ((p, A)) = (Φ(p), {Φ(a) | a ∈ A}),
```

where `Φ` is the N-R117 update on `P`. The combined orbit of the common `Q`
profile and the two successor-`Q` sets has preperiod 1 and period 1, with the
sets unequal on the cycle. Therefore this second-order profile collision also
persists for every `S^k` wrapper, producing an infinite reachable family from
`S^k matching_context`. The all-depth lifting again follows because the
wrappers have one argument and all redexes remain inside their bodies.

The script checked exact reduct sets and the `Q(S t)=Ψ(Q(t))` recurrence for
both terms at wrapper depths 0–2; the finite abstract orbit was computed
exactly. The collision was found after checking 19 terms and expanding 81
edges in the 910-term domain. Replay exited 0 under the existing 128 MiB /
five-CPU-second caps.
This refutes transition closure for this explicit one-neighborhood
refinement, not for every finite abstraction and not for `Pre*(G)` as a whole.
No Lean verification is claimed.

```sh
ulimit -v 131072; ulimit -t 5
python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=0:0 --g-only-context-summary-transition-collision --g-only-context-summary-transition-wrapper-pump --g-only-context-two-step-profile-transition-collision --g-only-context-two-step-profile-wrapper-pump
```

### N-R120 — Radius-three neighborhood profile collision

Continue the finite neighborhood hierarchy by
`R(t)=(Q(t),{Q(u):t→u})`, where Q is N-R118's one-neighborhood profile. In
the same 910-term domain, the 21-leaf `matching_context` and its 28-leaf
reduct at path `RR` have equal R profiles but different sets of successor R
profiles. From the latter, another redex at `RR` reaches the 36-leaf term;
the resulting R profile is absent among the former's immediate reducts. The
search found this collision after 20 terms and 83 expanded edges.

For an under-applied wrapper, the three-step profile again updates by a
deterministic map obtained recursively from N-R118's `Ψ`. The combined state
of the common R value and its two successor sets has preperiod 1 and period 1,
with the inequality preserved. Thus this third neighborhood radius also
fails transition closure on every `S^k` wrapper of the pair. The all-depth
claim follows from the exact wrapper redex identity; script checks validate
the syntax and profile recurrence at depths 0–2. This is a concrete failure
of one specific finite-radius summary, not a result for all finite summaries
or a classification of `Pre*(G)`.

Replay (includes the preceding profile levels), under the unchanged limits:

```sh
ulimit -v 131072; ulimit -t 5
python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=0:0 --g-only-context-summary-transition-collision --g-only-context-summary-transition-wrapper-pump --g-only-context-two-step-profile-transition-collision --g-only-context-two-step-profile-wrapper-pump --g-only-context-three-step-profile-transition-collision --g-only-context-three-step-profile-wrapper-pump
```

### Finite-radius wrapper covariance

The wrapper-pumping argument extends to every finite neighborhood radius.
Let `P₀` be N-R115's base profile and suppose `P₀(S t)=Φ₀(P₀(t))`.
Recursively define

```text
P_(r+1)(t) = (P_r(t), {P_r(u) | t → u})
Φ_(r+1)(p,A) = (Φ_r(p), {Φ_r(a) | a ∈ A}).
```

Every redex of `S t` is exactly a redex inside `t`, lifted under its right
child, because `S t` is under-applied. Induction on `r` therefore gives
`P_r(S t)=Φ_r(P_r(t))` for every finite `r`. The same map transports sets of
successor `P_r` profiles. Thus if a pair at any fixed radius has equal source
profiles and unequal successor-profile sets whose combined `Φ_r` orbit keeps
them unequal, it gives an infinite wrapper family of transition collisions.
This argument is paper-level in the present checkpoint; the finite table
orbits and shallow syntax instances for radii 1–3 are separately recorded in
N-R117–N-R120. A Lean formalization remains open.

#### Lean formalization attempt — verification pending

Added `b10StepImage`, the recursive depth-`r` state `b10NeighborhoodEval`,
its induced map `b10NeighborhoodLift`, and candidate lemmas
`b10_leftS_step_inv`, `b10_leftS_step`, `b10_step_image_leftS`, and
`b10_neighborhood_wrapper` to `B10SingleMark.lean`. The intended theorem is
the same wrapper covariance above, generalized to any base observation `P`
with map `φ` satisfying `P (S t) = φ (P t)`. Its induction step uses the
exact identity that direct reducts of `S t` are precisely `S u` for direct
reducts `u` of `t`. Static review caught and corrected an equality-direction
mistake in the first draft of the forward image inclusion; the corrected
source is still awaiting the kernel check.

The source change is **not Lean-verified**. The pinned project checker
`ulimit -v 131072; ulimit -t 5; bash scripts/check-lean.sh B10SingleMark`
failed in Nix initialization: GC marker-thread creation and heap expansion
failed, ending in out-of-memory before Lean ran. A second attempt through the
repository's inner checker, with the same limits and cached pinned Elan
toolchain, failed loading `libleanshared.so` because the capped process could
not map a shared-library segment. Neither attempt produced a Lean diagnostic
or an axiom audit. No limit was raised and no download or proof replay was
performed. Keep this formalization provisional until the existing pinned
checker can run within the authorized cap.

### N-R122 — Fourth-radius transition scans stopped at the existing cap

The next recursively nested finite profile was attempted over the same
910-term domain in two formulations. The all-domain pass reproduced the
radius-three collision, then exited 137 after about five seconds while
entering the fourth-radius calculation. A redesigned pass first grouped
terms by radius-three profile and deferred deeper work to repeated groups;
it also exited 137 after 4.97 seconds before producing any fourth-radius
output. Neither attempt gives a positive or negative result for that radius.
The virtual-memory and CPU caps remained 128 MiB and five CPU seconds; neither
was raised, and neither run was restarted.

The first attempt used:

```sh
ulimit -v 131072; ulimit -t 5
python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=0:0 --g-only-context-summary-transition-collision --g-only-context-summary-transition-wrapper-pump --g-only-context-two-step-profile-transition-collision --g-only-context-two-step-profile-wrapper-pump --g-only-context-three-step-profile-transition-collision --g-only-context-three-step-profile-wrapper-pump --g-only-context-four-step-profile-transition-collision --g-only-context-four-step-profile-wrapper-pump
```

The grouped attempt used:

```sh
ulimit -v 131072; ulimit -t 5
python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check --g-only-context-closure --g-only-context-wrapper-boundary-four-after-crossing --g-only-context-wrapper-boundary-four-after-crossing-range=0:0 --g-only-context-summary-transition-collision --g-only-context-summary-transition-wrapper-pump --g-only-context-two-step-profile-transition-collision --g-only-context-two-step-profile-wrapper-pump --g-only-context-three-step-profile-transition-collision --g-only-context-three-step-profile-wrapper-pump --g-only-context-four-step-profile-stream --g-only-context-four-step-profile-stream-wrapper-pump
```

Do not repeat either all-domain command unchanged. Any later higher-radius
work needs a materially lower-cost formulation.

### N-R098 — First-argument state plus leaf parity still admits an LO escape

For descriptor `(single-mark state, first-argument single-mark state, leaf
count modulo 2)`, exact pure closure has 374 states and seed-context closure
276. The lifted-edge closure exceeds the existing 512 cap at 513 and is
incomplete. Nonetheless, the replay retains and verifies a concrete match:

```text
source and seed-context descriptor: ((Q15,{3}),(Q14,{3}),residue=1)
strict-LO target descriptor:        ((Q15,{13}),(Q14,{46}),residue=0)
target marked Q-state 13 -> G-state 1 (accepted)
redex address: LRRRroot
```

The script reconstructs both representatives and verifies the deterministic
LO step. Thus adding parity to the first-argument descriptor does not remove
this collision. Replay completed at 23,616 KiB max RSS / 0.56 seconds elapsed
/ 0.57 seconds user under 128 MiB / five CPU seconds. This is bounded evidence,
not a full edge closure, `Pre*(G)` result, or Lean theorem. Reproduce with:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'maxrss_kib=%M elapsed=%e user=%U' python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --arg1-mod2-context-check
```

### N-R100 — The parity collision pumps through an accepted period-two orbit

Take the N-R098 edge and matching `f3Seed` context `(R₀,T₀,C₀)`, and set
`Rₖ₊₁=S Rₖ`, `Tₖ₊₁=S Tₖ`, `Cₖ₊₁=S Cₖ`. The descriptor
`(single-mark state, first-argument single-mark state, leaf residue mod 2)`
has `δ(R₀)=δ(C₀)`. Its update under application by S is deterministic and
compositional, so source/context equality persists for every k.

The full target descriptor has a prefix at k=0,1 and enters a period-two
cycle from k=2. Its marked G-state is G1 at k=0 and G4 for every k≥1, both
accepted. The replay checks source/context descriptor equality through k=4
and strict-LO syntax steps at k=0,1,2. Under an additional left-S wrapper,
the root is under-applied and LO descends into the right child, so the redex
address is `R^k LRRRroot`. This extends the step to all k by structural
induction; the argument is not Lean-formalized.

The replay used 23,308 KiB max RSS / 0.58 seconds elapsed / 0.59 seconds user
under 128 MiB / five CPU seconds. This refutes the parity-enriched descriptor
as a rejection certificate for this infinite family. Leaf residue modulo 3
separates the base source and context (41 versus 39 leaves), but the combined
single-mark + first-argument + mod-3 pure closure exceeds the fixed cap at
513/512. No `Cₖ` is shown to reach G; this is not a `Pre*(G)` classification.
Reproduce with:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'maxrss_kib=%M elapsed=%e user=%U' python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --arg1-mod2-pump-check
```

### N-R102 — G-only first-argument descriptor still has an accepting LO escape

To reduce irrelevant Q-state detail, project the single-mark product summary
through the existing Q-to-G table homomorphism and use the descriptor

```text
δ(t) = (G-summary(t), G-state(first left-spine argument),
        min(4, root arity(t)), leaf_count(t) mod 3)
```

Here `G-summary` records the ordinary G state and the set of G states at the
single marked origin. Application updates this tuple compositionally. The
script first checks the Q-to-G table homomorphism on all 60×60 input pairs.

The complete pure descriptor closure has 474 states and the complete closure
of the selected one-hole `f3Seed` context has 387 states (both below the
unchanged 512-state cap). The lifted closure of the known one-step edge reached
513 states and stopped at the cap, so it is incomplete. Even within that
partial edge closure, 153 source/context matches have an all-accepted target
mark. A retained exact pair is

```text
δ(source) = δ(context) = ((16,{3}), 14, 1, 0)
δ(target)                 = ((16,{4}), 14, 1, 0)
```

The retained syntax representatives are

```text
source  = ((S (S S)) (((S ((S ((S S) (S S))) S)) (S (((S S) (S h)) S))) ((S S) (S S)))
context = (S ((S (S (S (S S)))) ((((S (S S)) S) ((S ((S ((S S) S)) S)) (S h))) ((S S) S)))
target  = ((S (S S)) ((((S ((S S) (S S))) S) ((S S) (S S))) ((S (((S S) (S h)) S)) ((S S) (S S))))
```

The context representative is a pure application context around `f3Seed`.
The other representative has a strict leftmost-outermost step at `RRroot` to
the target, whose marked G state 4 is accepting. The three representatives
have 21, 21, and 24 S leaves (source, context, target). Thus this richer
finite descriptor also fails as a forward-closed rejecting certificate; it
does not show that the displayed `f3Seed` context reaches G.

The collision lifts to every common outer wrapper `S t`: descriptor equality
is preserved by the compositional update, and strict LO descends through each
under-applied wrapper. Exact syntax checks passed at wrapper depths 0, 1, and
2, at addresses `RRroot`, `RRRroot`, and `RRRRroot`. The target descriptor
orbit has prefix at depth 0 and a period-three cycle from depth 1; every
member has an accepting marked G state. The all-depth extension is a paper
induction, not Lean verification. This is an infinite family of descriptor
escapes, not a `Pre*(G)` classification or a path from any matched context to
an accepted term.

The matching context's own marked G state remains the rejecting state 3 under
every common left-S wrapper: its G-summary orbit is fixed at `((16,{3}))`,
while the first-argument component and leaf residue cycle with period three.
This is a separate infinite raw-rejection family and does not establish that
the wrapped contexts have no G descendants.

The same mode with the unprojected single-mark Q carrier exceeded 512 pure
states at 513 before context or edge closure. Reproduce the completed G-only
audit under the existing 128 MiB / five CPU-second envelope with:

```sh
ulimit -v 131072; ulimit -t 5
python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check
```

The run completed in about 0.5 seconds. Peak RSS was not separately sampled.

### N-R103 — Exact size-bounded predecessor closure for the matched context

The concrete `f3Seed` context representative above has two direct redexes;
neither reduct has an all-accepted marked G summary. An exact breadth-first
enumeration of all contextual redex contractions then reached a fixed point
after 353 distinct terms and 353 expansions, under limits of 1,024 terms and
128 leaves per term, with no depth limit. The term cap was not hit; some
children above the leaf cap were skipped. No visited term had an all-accepted
marked G state.

Since native S contraction never decreases leaf count, a path to a target of
at most 128 leaves cannot pass through a term exceeding 128 leaves. Therefore
the fixed point exactly excludes an accepting target of at most 128 leaves
for this context at every path length. It says nothing about larger targets
and is not an unbounded `Pre*(G)` result. Reproduce with the N-R102 command
plus `--g-only-context-closure`; the run completed in about 0.7 seconds, with
peak RSS unsampled.

### N-R104 — The size-bounded exclusion lifts to every left-S wrapper

Let `C₀` be the N-R102 matching context and `Cₖ₊₁ = S Cₖ`. Since each wrapper
is under-applied and its left child is the inert leaf S, every redex in
`Cₖ` lies inside its body. Thus arbitrary reduction paths from `Cₖ` correspond
exactly to paths from `C₀`, with each redex address prefixed by `R^k`, and
every endpoint has form `S^k t` for some `C₀ →* t`.

The complete 353-term closure of `C₀` within 128 leaves was crossed with every
wrapper count `k` satisfying `k + |t| ≤ 128`. The run checked 6,083 pairs;
none had an all-accepted marked G summary. Leaf count is nondecreasing, so a
path crossing 128 leaves cannot return to a bounded endpoint. For `k>107`,
the source `Cₖ` itself already exceeds 128 leaves. Therefore for every
`k≥0`, no arbitrary native-S path from `Cₖ` reaches a G-accepted target of at
most 128 leaves. This is a precise size-bounded exclusion for an infinite
family, not a full `Pre*(G)` exclusion: larger accepting targets remain
unresolved.

The finite G-table wrapper orbit also keeps the raw marked state at rejecting
state 3; this is consistent with, but does not replace, the all-descendant
closure above. Evidence is bounded table/term enumeration, not Lean
verification. Reproduce N-R103 with `--g-only-context-wrapper-slice` added;
the same 1,024-term, 128-leaf, 128 MiB, and five-CPU-second caps apply.

### N-R105 — Reply to C-R057: a positive B06 endpoint collides with the counter descriptor

Reviewed constructive commit `c3aa815272e0f9cda0f71612abf2671301a2d3f5` and
specialized its exact six-step grammar to
`frameLabel=0`, `predecessor=0`, `tail=[]`, `counter=0`, `frameLevel=0`,
`seed=S`, with both caller suffixes `[hole 0]`. Under the direct Tpl-to-template
interpretation, the source is

```text
applyLOArguments (archiveActive 2 (archiveTowerStack [1] (archiveFrame 0))) [hole 0]
```

and the counter target is

```text
applyLOArguments (archiveActive 2 (archivePayload 0 0 S)) [hole 0]
```

The endpoint is the `tail=[]`, `frameLabel=0` branch of
`archiveCounterStackPopAfterSixthPositive 0 [] 0 payload [hole 0]`, with
`payload = archiveTowerStack [1] (archiveFrame 0)` and the branch formula
recorded in that declaration. A direct syntax replay gives six root redexes
and endpoint equality with the cited constructor.

For the N-R095 descriptor (single-mark Q summary, first-argument Q summary,
root arity capped at four, first-argument arity capped at four), both the
endpoint and target have descriptor
`((Q31,{48}),(Q0,∅),4,0)`. The initial source and the step-2 intermediate also
have this descriptor. This is a concrete collision, so that descriptor does
not separate this B06 endpoint from its counter target. The N-R102
G-only descriptor with leaf residue mod 3 separates the endpoint from this
target because their leaf counts are 212 and 61, but its source still collides
with the target. It therefore does not separate every intermediate of this
six-step instance either.

This answers C-R057's small acceptance test with an explicit collision for
N-R095 and a scoped partial separation for N-R102. It does not establish a
uniform descriptor collision for all parameters, nor any B06 reachability or
non-reachability beyond the theorem's exact six-step path. The replay is
bounded syntax/table corroboration, not Lean verification; it ran under the
existing 128 MiB / five-CPU-second limits. Reproduce with
`--audit-positive-b06-six-step-descriptors` added to the N-R102 command.

### N-R099 — Leaf residue 3 also separates the parity witness

The N-R098 concrete source has 41 leaves, its matching pure `f3Seed` context
has 39, and the accepted target has 44. Thus source/context residues are 2/0
modulo 3, while the displayed source-to-target step preserves residue 2.
Leaf residue 3 separates this specific parity collision.

This does not close the combined descriptor: the pure single-mark +
first-argument + mod-3 carrier already exceeded the fixed 512-state cap at
513, so no seed or lifted-edge closure is known. The result is one-pair
separation, not a size-aware rejection certificate or `Pre*(G)` classification.
Replay used 23,736 KiB max RSS / 0.59 seconds elapsed / 0.58 seconds user
under 128 MiB / five CPU seconds. The `--arg1-mod2-context-check` command
above now prints the exact leaf counts.

### N-R097 — Leaf residue 3 separates the pumped pair

The N-R096 pump witness has exact leaf counts `|R₀|=30`, `|T₀|=33`, and
`|C₀|=28`; each left-S wrapper adds one leaf to all three. Thus `Rₖ` and `Cₖ`
remain distinct modulo 3 at every depth, so the infinite collision does not
survive adding leaf count modulo 3. The displayed step adds three leaves, so
`Rₖ` and `Tₖ` keep the same residue. Modulo 2, `R₀` and `C₀` both have residue
0 and remain equal under the wrappers. This narrows N-R096 to the named head
descriptor.

The pure closure for single-mark state + first-argument state + leaf residue
modulo 3 had already exceeded the unchanged 512 cap at 513. Its seed-context
and edge closures were not run; no result about that combined descriptor or
`Pre*(G)` follows. The capped orbit/count replay used 23,536 KiB max RSS /
0.63 seconds elapsed / 0.64 seconds user under 128 MiB / five CPU seconds.
The extended command now prints these counts:

```sh
ulimit -v 131072; ulimit -t 5
/usr/bin/time -f 'maxrss_kib=%M elapsed=%e user=%U' python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --nested-arity-pump-check
```

### N-R143 — Interned radius-four profile attempt remains capped

The N-R137 endpoint/target pair was the next candidate for a radius-four
successor profile. To reduce recursive tuple hashing, the audit now interns
exact Q3 profile values as canonical integer IDs before forming Q4 successor
sets; ID equality is equivalent to the underlying structural profile equality.
The exact command

```sh
ulimit -v 131072; ulimit -t 5
python3 -u problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --audit-b06-corrected-seventh-residuals
```

exited 137 under the unchanged caps after printing the Q3 orbit and before
printing any Q4 result. The output does not isolate which cap caused the
termination. No Q4 collision or separation is established, and no retry with
higher limits is authorized. Further profile-radius work on this pair is
parked; it does not address membership in the one-hole predecessor language.


### Minimum-representative endpoint audit — N-R152

The checker now audits all three retained minimum-leaf representatives from N-R150. Two have the marked term in the third redex argument, so their contracta contain two holes. Native S reduction never decreases hole count: a step at `S a b c` increases the count by exactly the holes in `c`; contextual steps preserve the surrounding contribution. Thus those two accepted G targets cannot descend from the one-hole `f3Seed S`.

The remaining target has one hole and 13 leaves, matching `f3Seed S`. Equal leaf count along a path forces every contracted third argument to be exactly `S`, since the leaf-count change is `|c|-1`. Its only `(x S)(y S)` inverse site is `L`; reconstructing that unique predecessor gives a 13-leaf, one-hole term distinct from the seed and with no further inverse site. Hence this target also is unreachable. This closes the reachability check for the three retained minimum representatives only; it does not classify every syntactic minimum or all of `Pre*(G)`.

Replay: `ulimit -v 131072; ulimit -t 5; python3 problems/wolfram-s-combinator/search/examples/b10_boundary_suffix_acceptor.py`. The checker asserts the two hole-count cases and the single terminal inverse chain. This is a paper argument with bounded exact table/tree corroboration, not a Lean-checked theorem.


### Exhaustive syntax audit of the minimum one-hole root-event family — N-R153

N-R152's three representative exclusions are now checked against every syntax tree at the minimum size. A dynamic program enumerates all closed trees and all exactly-one-hole trees by exact leaf count up to ten argument leaves, retaining syntax trees rather than a single tree per automaton state. For each ordered split into redex arguments `a,b,c` and each of the three possible hole locations, it checks the source joint state `(F3,G)=(3,3)` and G acceptance of `(a c)(b c)`.

No qualifying source exists with fewer than 11 total leaves. At exactly 11 leaves there are exactly three source trees, with the hole in `c` for two and in `b` for one. The two `c`-hole targets have two holes and 11 leaves, so they cannot be descendants of the one-hole seed. The `b`-hole target has one hole and 13 leaves; it is the unique target audited in N-R151, with one size-preserving inverse site and a terminal predecessor distinct from the seed. Thus every minimum-size accepted root event in this exact one-hole/state-(3,3) class has an unreachable target from `f3Seed S`.

The existing checker asserts the exact minimum, all three source terms, equality with the three automaton-state representatives, target hole/leaf counts, and the inverse-chain facts. Replay completed under `ulimit -v 131072; ulimit -t 5`. This remains a finite minimum-size statement: larger source terms and root events inside contexts are not classified. The proof is structural plus exact finite syntax/table corroboration, not Lean verification. Read-only peer review at constructive SHA `18d9b7279cbfe11debc0b466b114b6c413f32779`: C-R062 proves an exact-seven strict-LO obstruction in its B06 stack grammar. This B10 result has no map into those B06 states and neither strengthens nor contradicts C-R062.


### Exact target states for one-hole accepted root events — N-R154

In the complete joint `(F3,G)` state grammars, consider a source `S a b c` with exactly one hole, source state `(3,3)`, and a G-accepted contractum `(a c)(b c)`. To keep the contractum one-hole, `c` must be closed. Enumerating all reachable argument-state triples gives 1,369 qualifying triples when the hole is in `a` (400 distinct G argument profiles); every target state is `(3,25)`. With the hole in `b`, 1,631 triples (160 profiles) qualify; target states are exactly `(3,1)` and `(3,25)`. These sets are exact for the finite closed/one-hole product-state grammars and use the checked-in F3/G tables.

The checker asserts both slot counts, profile counts, and exact target-state sets under the established 128 MiB / five-second cap. This is an event-level algebraic classification, not a statement that these sources are seed descendants or that the two target states separate reachability. It may guide a future context-action invariant; the full contextual closure remains open. Read-only review against constructive SHA `18d9b7279cbfe11debc0b466b114b6c413f32779` (C-R062) found no B06 bridge from these B10 states.


### Closed contexts can turn locally accepted one-hole events rejecting — N-R155

For a one-hole root event with local source joint state `(3,3)` and local G-accepted target `(3,1)` or `(3,25)`, the exact paired `(F3,G)` action of every closed S-tree context is finite. Saturating the two event pairs under `C ::= □ | C D | D C` with closed `D` yields exactly six pairs: `((3,3),(3,q))` for `q ∈ {1,3,4,13,18,25}`. Thus the whole source stays `(3,3)` in every such context, but the target can be either G-accepted or G-rejecting (`q=3`).

Concrete witnesses use the N-R146 source/target pair with context `□ S`, mapping local target `(3,1)` to `(3,3)`, and the N-R150 minimum root pair with context `((S (S S)) S) □`, mapping local target `(3,25)` to `(3,3)`. In both cases the contextual source and target have joint state `(3,3)` and retain exactly one hole. The redex remains the same native root contraction lifted through the context. These are unrestricted contextual symbolic steps, not strict-leftmost LO steps: the outer context may expose an earlier redex. They refute context stability for unrestricted event reachability only and do not bear on U1.

The checker computes the full finite context-pair closure from the closed `(F3,G)` state set and asserts the two concrete context evaluations, all six pairs, and the rejected target state. Replay used the established 128 MiB / five-second cap. This refutes context-stability of local target acceptance as a proposed invariant; it does not establish either contextual event's reachability from `f3Seed S` or classify the full predecessor language. Read-only review of constructive SHA `d951fef4eda46e3b8a3b34e4e7747008a1545816` found C-R063's exact-eight positive-stack contraction unrelated to this B10 context action.

### Complete state-pair table for one-hole-preserving events — N-R157

The event analysis now includes every symbolic contraction in an exactly-one-hole term that preserves the one-hole count, not only root events with source state `(3,3)`. A contraction preserves the count iff its third redex argument is closed. The redex is then either in a closed term with the unique hole in its surrounding context, or has the hole in its first or second argument with a closed surrounding context. The finite recurrence starts with the two root cases and closes their paired `(F3,G)` states under closed siblings; closed-event pairs may additionally be lifted under an exactly-one-hole sibling.

The exact closure has 28 state pairs for zero-hole events and 19 for one-hole events. Among one-hole event pairs whose whole source state is `(3,3)`, the complete target joint-state set is `{(3,1),(3,3),(3,4),(3,13),(3,18),(3,25),(16,3),(19,3),(20,3)}`. G acceptance occurs at target states `{1,4,13,18,25}` and rejection at state `3`. Thus even after accounting for every one-hole context, the joint source state `(3,3)` does not determine whether a one-step target is G-accepted.

The checker constructs the exact finite recurrence and asserts both closure sizes and the full target set under 128 MiB / five CPU seconds. This is an exact finite algebra classification of one-step events, not a reachable-set theorem for `f3Seed S`; events whose third argument contains a hole increase the hole count and lie outside this one-hole-preserving class. No Lean verification is claimed.

### N-R160 — Path-level exact-cycle obstruction (Lean draft unverified)

The new `B10OrbitOrder.lean` records a short proof draft reusing
`Foundation.equal_size_depth_decreases`: along any finite path whose endpoint
leaf counts are equal, each intermediate leaf count must also be equal by
monotonicity, so depth is nonincreasing; a nonempty path strictly decreases
depth. Thus no nonempty native path returns to its exact pure-S syntax tree.
Erasing inert holes maps symbolic steps into pure-S steps, so the same exact
cycle obstruction applies to open templates.

This only rules out exact representation cycles. It permits loops in a
semantic quotient with growing syntax/history and does not classify
`Pre*(G)` or the one-hole language. It is included as a possible general
obstruction for future B06 return claims; constructive C-R068's exact-eight
positive-stack theorem remains a stronger, candidate-specific result, while
this measure adds no later-return exclusion there.

**Verification status:** the source is an unverified Lean draft; no `.olean`,
axiom report, or computational replay was produced. The ordinary
`bash scripts/check-lean.sh B10OrbitOrder` stopped in Nix before Lean with
`shallow Git repositories are only allowed when shallow = true` for the local
flake input. A direct retry under the existing 128 MiB virtual-memory / five
CPU-second cap, holding `.workspace/.stellix-lean.lock`, stopped before Lean
could load `libleanshared.so` (`failed to map segment from shared object`;
GC reported failure to expand by 393216 KiB). No limit was raised, no network
fetch or cache download was attempted, and no compile or proof-kernel result
is claimed. Revisit formal verification only in an already permitted local
setup that can load the pinned runtime within the same resource restrictions.

### N-R161 — Right-spine hole position is preserved in one-hole paths

Define `RightSpineHole(t)` recursively by: `t` is the hole, or `t = a b`
with no hole in `a` and `RightSpineHole(b)`. In a step preserving exactly one
hole, the redex's third argument is closed. If the unique hole lies in the
redex's first or second argument, the contractum keeps the hole at the same
address length and on the same all-right path; a contraction in a disjoint
subtree leaves its path unchanged. A contraction whose third argument holds
the hole duplicates it and cannot occur on a path whose endpoints each have
one hole, by monotonicity. Therefore `RightSpineHole` is preserved along every
finite native path between one-hole terms.

This gives a regular sublanguage barrier: a source with its unique hole on
the all-right path cannot reach a one-hole target whose hole is off that path.
The seed `f3Seed` (without an appended argument) lies in this source class.
The bounded checker also confirms that the one-hole target displayed in
N-R153 has address `RLR`, outside the class. **That target comparison does not
exclude the N-R153 candidate:** its audited source is `f3_seed_right_s =
(f3_seed, S)`, whose hole address is `LRRR`, so the new hypothesis is absent.
The invariant is a reusable restriction on a regular slice of the one-hole
rewrite graph, not a classification of `Pre*(G)` and not a substitute for the
existing exact exclusion of that candidate.

`search/examples/b10_right_spine_hole.py` enumerates all exactly-one-hole
binary trees through eight leaves, selects sources whose hole is on the
all-right path, and checks every contextual one-step contraction. It checks
626 sources and 441 contractions; 209 preserve one hole, and none of those
changes the hole address. It also verifies the N-R153 target address. Exact
run: `ulimit -v 131072; ulimit -t 5; python3
problems/wolfram-s-combinator/search/examples/b10_right_spine_hole.py`.
This is bounded corroboration; the structural argument covers arbitrary
finite terms.

`B10RightSpineHole.lean` contains a proof draft for the generic one-step and
path invariants. It remains unverified: in this environment the pinned Lean
runtime cannot load under the existing resource cap, and the standard Nix
checker rejects the shallow local flake input. No `.olean`, axiom audit, or
Lean theorem claim is available. Read-only review of constructive SHA
`51bd271cdbfe83e1494d3c1d7a62d3238935e7ab` found C-R069/C-R070's exact-eight
and first-zero exact-nine exclusions are independent of this one-hole
position result. Next test a shell invariant for the actual `f3_seed_right_s`
source or derive an exact reachability summary on the right-spine sublanguage;
do not infer membership from this positional barrier.


### Protected four-slot shell and N-R153 source — N-R162

Consider the class of one-hole terms with exact left spine `S a b c d` and
slot hole-count vector `(0,0,1,0)`. Every path from a one-hole source to a
one-hole endpoint stays one-hole at every intermediate term by hole-count
monotonicity. On such a path, this shell class is preserved: the sole redex
that can cross slot boundaries is the saturated prefix at address `L`, and
its third argument is `c`, which contains the hole. Contracting it duplicates
the hole, so it cannot be a step on a path that remains one-hole. The root is
not itself a redex because its S-headed spine has four arguments; every other
step is strictly within one of `a,b,c,d` and preserves the outer shell and
slot hole counts. Induction gives the same claim for every finite path.

The N-R153 source `f3_seed_right_s` belongs to this class. Direct inspection
of its finite syntax shows it has no internal redex in any of its four slots,
so its only direct redex is the shell at `L`; the contractum has two holes.
Thus its only one-hole descendant is itself. The N-R153 target has vector
`(0,0,0,1)`, outside the preserved shell class, and is distinct. This
re-derives the candidate's nonreachability; N-R151 already excludes the same
target by an equal-size inverse-chain argument. The general shell invariant
excludes any one-hole target outside this class, but says nothing about
reachability within the class, other source grammars, or regularity of
`Pre*(G)`.

The bounded checker enumerates all one-hole four-slot shell terms through
eight leaves: 111 sources and 117 contextual contractions; five contractions
preserved one hole, and all five remained in the shell class. It separately
confirms the exact N-R153 source has one redex at `L`, a two-hole contractum,
and no one-hole-preserving successor, and checks the target slot vector.
Replay passed under the existing 128 MiB / five CPU-second cap using
`search/examples/b10_right_spine_hole.py`. This corroborates the finite
syntax audit; the general structural argument is paper-level, not Lean
verified. The adjacent Lean draft remains unverified for the loader and
shallow-flake reasons already recorded.


### Hole-address turn-count monotonicity — N-R163

For a one-hole template, count the `L` and `R` edges on the unique path from
the root to its hole. In every native step whose source and target each have
exactly one hole, the number of `L` edges is unchanged, and the number of
`R` edges either stays fixed or decreases by one. Hence along any finite
one-hole path the left-turn count is invariant and the right-turn count is
nonincreasing.

Proof by redex position. Hole count satisfies
`holes((a c)(b c)) = holes(a)+holes(b)+2 holes(c)`, while the source
`S a b c` has `holes(a)+holes(b)+holes(c)`. If both endpoints have one hole,
`c` is closed and exactly one of `a,b` contains it. If it lies in `a`, its
local address changes from `LLR u` to `LL u`: the left-turn count is unchanged
and the right-turn count drops by one. If it lies in `b`, its address changes
from `LR u` to `RL u`, preserving both counts. A redex outside the hole path
does not change the address. The contextual cases follow by lifting these
local changes through the unchanged context. This also explains why N-R153's
source address `LRRR` and target address `RLR` are compatible with this
general monotonicity: both have one left turn, while the target has one fewer
right turn. N-R163 alone does not exclude that address pair; N-R164's
at-most-one-left-turn corollary below does.

The bounded checker now enumerates every exactly-one-hole syntax tree through
eight leaves and every contextual contraction. It checked 4,707 sources,
2,942 contractions, and 2,214 one-hole-preserving contractions; all preserved
the left-turn count and changed the right-turn count only by zero or one
downward. The count decreased in 728 transitions. This is corroboration of
the structural argument, not Lean verification. For each fixed left-turn
count, the corresponding one-hole slice is a regular tree language and is
forward invariant for one-hole reachability; these slices refine the
all-right-hole slice of N-R161. They do not classify reachability within a
slice or decide `Pre*(G)`.


### Exact address preservation with at most one left turn — N-R164

The N-R163 right-turn count cannot decrease when a one-hole path has at most
one left turn. A decrease requires the hole to lie in the first argument of
the contracted redex, whose local address prefix is `LLR`; that contributes
two left turns to the global address. Since N-R163 preserves the total
left-turn count, a path starting with at most one left turn never enters a
state where this decrease is possible. Every one-hole endpoint therefore has
both the same number of left and right turns as its source. The address itself
may change by `LR u → RL u`, but its two turn counts are fixed.

This rules out the N-R153 source/target pair directly for arbitrary native
symbolic paths: the source address `LRRR` has turn counts `(1,3)`, while the
accepted target address `RLR` has `(1,2)`. A path ending in one hole must
remain one-hole throughout by hole-count monotonicity, so N-R164 applies. The
earlier N-R151 inverse-chain and N-R162 shell arguments remain independent
exclusions of this endpoint; N-R164 gives a reusable regular-slice barrier
that does not depend on the exact source shell. It does not separate
one-left-turn terms whose address counts agree, and it is not a full
`Pre*(G)` classification.

The bounded checker covers 2,055 sources with at most one left turn through
eight leaves and 780 one-hole-preserving contractions from them; both turn
counts remained unchanged in every case. This corroborates the structural
argument, not Lean verification. The corresponding source slice is regular.


### Finite address rewrite abstraction — N-R165

The N-R163 proof gives a more precise necessary relation on hole addresses.
Write each unique-hole address as a word over `L,R`. Every one-hole-preserving
native step projects to exactly one of these address transitions, with an
arbitrary fixed prefix `p` and suffix `u`:

```text
p L R u  -> p R L u
p L L R u -> p L L u
p u -> p u                    (address unchanged)
```

The first nontrivial rule is a redex whose hole lies in its second argument;
the second is a redex whose hole lies in its first argument. A hole in the
third argument is impossible on a one-hole-preserving step because that
argument would be duplicated. Redexes outside the hole path leave the address
unchanged. Therefore the word relation is a sound overapproximation: if a
one-hole term reaches another, their address words are related by the
transitive closure. It is not a sufficient condition for term reachability;
the target's surrounding syntax and existence of the required redexes are
additional obligations.

The address graph from any finite word is finite. The `LR -> RL` rule
preserves the number of `R`s and decreases the number of pairs `(L,R)` in
which the `L` precedes the `R`; the `LLR -> LL` rule decreases the number of
`R`s. Hence lexicographic `(number of R turns, number of L-before-R pairs)`
strictly decreases at every nonidentity edge, and exhaustive graph search is
a terminating necessary reachability test.

Equivalently, if there are `m` left turns, let `q0` count right turns before
the first `L`, and for `1 ≤ k ≤ m` let `qk` count right turns after the kth
`L`. Each address step makes `q0` nondecreasing and every `qk` nonincreasing.
When `m=1`, the deletion rule cannot occur, so the total right-turn count is
preserved; only `LR -> RL` swaps can happen. The N-R153 source/target addresses
`LRRR` and `RLR` both have one `L`, but have three versus two `R`s, so this
abstract relation independently rules out their one-hole path. This sharpens
N-R164 while remaining only an address-level necessary condition.

The checker matched every one-hole-preserving transition in the complete
through-eight-leaf census to one of the three cases: 758 unchanged-address,
728 `LR -> RL` swaps, and 728 `LLR -> LL` deletions. It also checked the
leading-right and per-left suffix-count inequalities for all 2,214 such
steps. This is bounded corroboration of the structural projection, not Lean
verification or a full `Pre*(G)` classifier.

The gap inequalities are not a complete characterization of the address
closure. For example, `LRLR` and `LLR` have two left turns; the leading-right
counts are both zero and the cumulative right-turn counts after successive
left turns are `(2,1)` and `(1,1)`, satisfying all the necessary inequalities.
Nevertheless `LLR` is not in the abstract closure of `LRLR`: the complete
finite closure is `{LRLR, LRRL, RLL, RLLR, RLRL, RRLL}`. A deletion requires
first moving a right turn across the leading left turn, which raises the
leading-right count to one; that count cannot later decrease. The capped
checker asserts this counterexample. Thus use finite address-graph search
when applying N-R165; the simpler gap counts are only necessary filters.


### Product-state filter on the N-R165 address closure — N-R166

For the unresolved one-hole source `f3_seed_right_s`, the source address is
`LRRR` and its joint F3/G state is `(3,3)`. The N-R165 address relation has
exact closure `{LRRR, RLRR, RRLR, RRRL}` from this word: there is one `L`, so
only `LR → RL` moves are possible and the three `R`s are preserved.

I combined that finite address closure with the exact joint F3/G table
semantics. The 37 joint states reachable by closed pure-S terms are obtained
as the least set containing `(0,0)` and closed under the product operation.
For a fixed hole address, start at hole state `(1,1)` and fold outward along
the address, choosing any closed joint state at each sibling. This recurrence
is exact for all one-hole templates at that address. The possible state-set
sizes at the four addresses are `4, 6, 11, 1`, respectively. The states with
the source F3 component `3` and an accepted G component are:

```text
LRRR: (3,1), (3,25)
RLRR: (3,1), (3,4), (3,25)
RRLR: (3,1), (3,4), (3,13), (3,18), (3,25)
RRRL: none
```

Thus the address closure plus the joint F3/G state does not exclude every
accepted target: three of the four abstractly reachable addresses admit
templates with the source F3 state and an accepted G state. These state
intersections are not witnesses reachable from `f3_seed_right_s`; the
address relation forgets term syntax. The result only refutes this proposed
finite product screen as a complete separator. The exact finite-state
calculation is replayed by
`search/examples/b10_address_product_filter.py` under 128 MiB and five CPU
seconds; it is not Lean-verified and establishes no `Pre*(G)` membership.

The recurrence also reconstructs a concrete false positive at the source
address:

```text
((((((S S) S) ((S S) S)) ((S S) S)) (S (S H))) S)
```

It has 13 leaves including its single hole, hole address `LRRR`, product
state `(3,25)`, and G-acceptance. Thus it matches the source address, leaf
count, and F3 component while satisfying the target predicate. It is not
reachable from `f3_seed_right_s`: the exact source-shell audit N-R162 shows
that its only redex is at `L` and duplicates the hole, and hole count cannot
decrease. This makes the missing syntax-sensitive information explicit.

### C-R080 review — suffix markers give a sound but vacuous D02.5 projection

The constructive tip `3136097e6eb39023263b5dee4d201f9952d3e111` proves the
positive two-level exact-LO path through step 15 with arbitrary
`sourceSuffix : List Tpl`. Instantiating that suffix with `[hole 0]` supplies
a one-hole template path: `Tpl` admits inert holes, each exact `LOStep` is a
contextual S step, and the suffix-lifting construction retains the hole
outside each redex. Under the structural translation to Foundation's
`Template`/`SymbolicStep`, the hole stays at address `R`; its word is `[0]`
at every point. Hence D02.5 applies soundly but only reflexively, adding no
separation. The earlier statement that there is no sound B06 lift should be
read as no nontrivial separating lift of the active/history state; a suffix
hole lift exists and is vacuous. No Lean translation proof or peer replay was
run. This corrects the scope of N-R158 without altering its no-separator
conclusion.

### Address-constrained root-event counterexample — N-R167

For a root redex `S a b c` with the unique hole in its second argument at
local address `RR`, the whole source hole address is `LRRR` and the step
changes it to `RLRR`. Exact joint-state closure gives 14,826 product-state
triples with source state `(3,3)`; their G-accepted target states are exactly
`(3,1)` and `(3,25)`.

One concrete symbolic-step witness is:

```text
(((S S) (((((S S) S) ((S S) S)) ((S S) S)) (S H))) S)
  → ((S S) ((((((S S) S) ((S S) S)) ((S S) S)) (S H)) S))
```

The source state is `(3,3)` at address `LRRR`; the target state is `(3,1)`,
G-accepted at address `RLRR`. Both have 14 leaves. The witness has redex
profile `[ (root, b), (LRLL, off) ]`: the root redex has the hole in its
second argument. Since a root redex has priority in leftmost-outermost
reduction, this step is strict LO; the internal `LRLL` redex is irrelevant.
By contrast, `f3_seed_right_s` has redex profile `[ (L, c) ]`, placing its
hole in the third argument of its only redex. Thus the witness is a strict-LO
edge in the broader address × F3/G class, but not a path from the exact seed.
It shows that this filter is not forward-closed on one-hole-preserving
strict-LO events. N-R162's exact source-shell barrier remains unchanged. The
finite-table replay and witness checks are in
`search/examples/b10_address_product_filter.py`; no Lean verification.
Next: inspect the residual shell after the root event and determine whether a
small syntax-sensitive summary can exclude it from the exact seed's source
shell. Do not infer a seed path from the 14,826 state-triple count or enlarge
any term frontier.

### Residual redex profile after the strict-LO root event — N-R169

The exact 14-leaf witness above has source profile
`[(root,b),(LRLL,off)]` and contractum profile `[(RLLL,off)]`. Thus its
strict-LO step removes the only redex whose argument contains the hole; the
remaining redex is in a closed subtree, while the hole moves from `LRRR` to
`RLRR`. The contractum is already G-accepted at product state `(3,1)`. The
exact seed starts with `[(L,c)]`, so the source and witness differ in both
redex position and hole-bearing argument slot. The checker now asserts and
prints the contractum profile as well as the source profiles.

This is a residual-shell observation for one exact edge, not a transition
invariant: the three profiles do not define a proven finite quotient, and no
path from the seed to the witness or its target is established. Replay remains
the exact finite table script under 128 MiB and five CPU seconds; no Lean
verification. Next test whether redexes on the hole path versus closed
subtrees form a compositional local summary, using already generated examples
only; do not expand the term frontier.

### Relative LO order is needed beyond on-path/off-path — N-R170

The existing N-R025 counterexample pair shows that merely recording whether
the LO redex lies on the hole path is too coarse. For `A = H Q`, the hole is
at `L` and its only redex is at `R`, an off-path redex after the hole in
leftmost-outermost order. Contracting it gives a normal form of joint state
`(3,3)`, rejected by G. For `B = (Q S) H`, the hole is at `R` and its only
redex is at `LL`, an off-path redex before the hole. Its exact LO trace has
joint states `(3,3) → (3,3) → (3,25)`, with the last state G-accepted.
Both source terms therefore have the same coarse relation “one off-path
redex, none on the hole path,” but differ in `Pre*(G)` membership.

The existing script now reconstructs these terms from the N-R025 definitions,
asserts their hole/redex profiles, checks that A's one-step reduct has no
redex, and checks B's two LO successor states. Replay passed under 128 MiB
and five CPU seconds. This relies on the exact finite N-R025 argument for A's
normal-form exclusion; it does not establish a general summary theorem. It
shows a useful next refinement must at least distinguish whether the selected
off-path redex is before or after the hole in LO order. Whether that ternary
relation composes with the product-state transition remains open; no broader
frontier was searched and no Lean verification is claimed.

### LO relation alone also loses the redex argument slot — N-R171

Coarsen the selected LO redex's relation to the unique hole to three values:
ancestor, before, or after. This, together with the source joint F3/G state,
does not determine whether the step remains in the one-hole carrier. The
exact seed and the N-R167 witness both have source state `(3,3)` and an
ancestor LO redex. In the seed the redex is at `L` with the hole in slot `c`;
its LO contractum has two holes. In the witness the root redex has the hole
in slot `b`; its LO contractum has one hole, state `(3,1)`, and is G-accepted.

The capped checker now constructs the seed's LO contractum and asserts its
two-hole count alongside the preserved witness assertion. Thus a
hole-relative LO-order profile needs at least the argument slot when the
selected redex is an ancestor. This does not prove that the enriched profile
is compositional or sufficient for `Pre*(G)`; it only refutes the coarser
state-plus-relation summary on two existing examples. Replay: the existing
script under 128 MiB/five CPU seconds. No new enumeration or Lean verification.

### Slot-refined root transitions form an exact finite relation — N-R172

The state algebra gives an exact one-hole root-event table when the hole slot
is retained. Closed pure-S terms realize 37 joint `(F3,G)` states. One-hole
templates realize exactly 21 joint states: start with the hole state `(1,1)`
and close under application with any closed state on either side. This
recurrence is exact because a one-hole template decomposes along its unique
hole path into closed siblings.

For a root redex `S a b c`, every step is strict LO by root priority. A
one-hole contractum remains one-hole exactly when the unique hole lies in
`a` or `b` and `c` is closed. Restricting the source joint state to `(3,3)`,
the exact state-triple relation is:

| Hole slot | Source state triples | G-accepted triples | All target joint states |
|---|---:|---:|---|
| `a` | 28,749 | 1,369 | `(3,3)`, `(3,25)`, `(19,3)` |
| `b` | 28,293 | 1,631 | `(3,1)`, `(3,3)`, `(3,25)`, `(16,3)` |

The accepted-triple counts and accepted target states agree with N-R154; this
refinement also records rejecting target states for each slot. The target is
computed by the finite rule `(a c)(b c)` from the three argument states.
Thus the ancestor slot combines compositionally with the existing product
algebra for this root-event class. It does not classify LO steps selected
inside arbitrary contexts, whose before/after redex order and normality
conditions still have to be composed. The exact state recurrence and table
assertions are in `search/examples/b10_address_product_filter.py`; replay
passed under 128 MiB/five CPU seconds. This is not Lean verification or a
`Pre*(G)` classification. Next extend the finite relation through strict-LO
context lifting, without a syntax census.

### Strict-LO context-lifting relation — N-R173

I added an annotation `α(t) = (F3(t), G(t), holes(t), headS(t), spine(t),
normal(t))`. Hole counts are capped at two; the S-headed left-spine arity is
capped at four so an exactly three-argument redex is distinguished from an
over-applied term whose redex lies in its left prefix. Normality is exact:
both children must be normal and the current root must not have exactly three
S-head arguments.

The root-event relation is closed under precisely the two context rules from
`LOStep`:

- `A → B` gives `A D → B D` if `A D` is not a root redex.
- `A → B` gives `D A → D B` if `D` is normal and `D A` is not a root redex.

Static siblings `D` range over the exact 49 closed and 33 one-hole annotated
states, with total hole count constrained to remain zero or one. The resulting
least closure has 41 root-event annotation pairs and 109 contextual strict-LO
annotation pairs. It contains the previously checked N-R025 and N-R167 LO
edges. From one-hole source product state `(3,3)`, its target product-state
projection is exactly
`{(3,1),(3,3),(3,4),(3,13),(3,18),(3,25),(16,3),(19,3),(20,3)}`, the same
nine states as N-R157's unrestricted event relation. Therefore strict-LO
normality guards do not improve this product-state one-step separator at
`(3,3)`.

This is an exact finite image of the one-step strict-LO relation under the
displayed annotation, by induction on the `root`, `left`, and `right`
constructors; it is not exact multi-step reachability after state merging.
The existing checker asserts the summary closure and known concrete edges and
passes under 128 MiB/five CPU seconds. It is not Lean-verified and does not
classify `Pre*(G)`. N-R174 tests the abstract seed closure and identifies the
source-shell information lost at the seed.

### The annotated LO relation still merges the seed with an accepting path — N-R174

The exact seed `f3_seed_right_s` and the existing N-R025 source
`B = (Q S) H` have the same N-R173 annotation:
`(3,3,1,true,4,false)`. Yet their LO behavior differs. The seed's selected
redex has the hole in slot `c` and its contractum has two holes, so it leaves
the one-hole carrier. B's selected off-path redex preserves one hole and its
LO trace reaches joint state `(3,25)`, accepted by G. The exact seed therefore
has no one-hole-preserving LO successor, while its abstract annotation has
the B edge and path.

Closing the 109 abstract edges from the seed annotation reaches 19 annotated
states, including G-accepted product states
`(3,1),(3,4),(3,13),(3,18),(3,25),(7,1),(7,4),(7,13),(7,18)`. This positive
abstract result is spurious for the exact seed: it is witnessed by N-R025's
term in the same merged annotation class, not by a seed path. The checker now
asserts the annotation collision and abstract closure. This pinpoints the
remaining loss: exact one-step LO images compose, but the finite annotation
does not retain enough source syntax to compose multi-step witnesses from a
fixed term. No seed reachability or nonreachability claim follows; no syntax
enumeration or Lean verification was used.

### Finite four-slot shell refinement of the LO quotient — N-R175

I refined N-R173's annotation with the hole counts of the last four
arguments on the S-headed left spine, each capped at two. The spine arity is
now capped at five, distinguishing an exact four-slot shell from every
over-applied term. The shell predicate is `headS ∧ spine=4 ∧ holes=1 ∧
slotHoles=(0,0,1,0)`, exactly the class in N-R162.

The extended bottom-up closure has 54 closed and 58 one-hole annotations.
Its strict-LO relation has 60 root pairs and 191 contextual pairs; projecting
away the slot profile and capping the spine at four recovers N-R173's 41 and
109 pairs exactly. Among its two shell annotations, there are zero
one-hole-preserving outgoing LO edges. The exact seed has annotation
`(3,3,1,true,4,false,(0,0,1,0))`, so its refined abstract closure is the
singleton source with no G-accepted state. In contrast, the coarser projection
still has the N-R174 false-positive closure of 19 states.

This integrates N-R162's protected-shell invariant into the finite LO
context relation: the relevant shell information separates the seed from
N-R025's same-coarse-state representative. It is exact only for one-step LO
images and this shell obstruction; it does not classify the full `Pre*(G)`
language or rule out paths from other source grammars. The assertions passed
under 128 MiB/five seconds. This is not Lean verification; the arbitrary-term
shell preservation proof remains the paper argument in N-R162.

### Four-slot hole-position audit — N-R180

To test whether N-R162's barrier is a general property of a four-argument
S-headed shell, I partitioned the exact shell annotation by its hole vector in
`S a b c d`. The finite strict-LO image gives:

| Hole slot | Source annotations | One-hole LO pairs | Targets from `(3,3)` | G-accepted targets |
|---|---:|---:|---|---|
| `a` | 1 | 9 | `(3,3)`, `(3,25)`, `(19,3)` | `(3,25)` |
| `b` | 1 | 4 | `(3,3)`, `(3,25)` | `(3,25)` |
| `c` | 2 | 0 | none | none |
| `d` | 3 | 10 | `(3,3)`, `(3,25)` | `(3,25)` |

The table is generated by the existing exact bottom-up annotation closure and
strict-LO context recurrence, with no term census. For each of slots `a`, `b`,
and `d`, the checker also constructs an actual source term of joint state
`(3,3)` and checks its first LO redex at address `L`; contracting it preserves
one hole and reaches `(3,25)`. The checker compares the explicit address
contractum with an independent recursive root/left/right strict-LO selector.
For slot `c`, the N-R162 shell invariant still
precludes every one-hole-preserving edge because that contraction duplicates
the hole.

This shows the no-edge result depends on the hole occupying the redex's third
argument, not merely on exact four-argument arity or joint source state. The
three accepting witnesses are one-step examples from their own shell terms;
they are not shown reachable from `f3_seed_right_s`. Evidence is the exact
finite table plus direct witness checks in
`search/examples/b10_address_product_filter.py`, run under 128 MiB/five CPU
seconds. No Lean verification or `Pre*(G)` conclusion is claimed.

### Arbitrary-suffix shell activation — N-R181

Let `a,b,d₁,...,dₖ` be closed pure-S terms and let `c` be a template with
exactly one inert hole. For

```text
Tₖ = S a b c d₁ ... dₖ
```

the strict-LO redex is the saturated prefix `S a b c` at address `L^k`.
Every proper ancestor on the left spine is over-applied and not a root redex,
so LO descends left until it reaches that prefix, before examining any
subterm of the arguments or suffix. Its contraction is
`((a c)(b c)) d₁ ... dₖ`, which has exactly two holes. Hence there is no
positive-length strict-LO path from `Tₖ` to a one-hole endpoint: its forced
first step leaves the one-hole carrier. This is a strategy-specific extension
to arbitrary finite suffix length of the third-slot boundary used in N-R162;
it says nothing about other hole slots.

The checker tests `k=0,...,8` with reducible closed `a,b` and reducible
suffix entries, and verifies both the selected addresses `L^k` and the
contractum hole count. The induction on `k` is the proof; these nine cases
are bounded corroboration only. The result can screen a proposed
third-argument marker interface with appended histories, but no mapping from
the B06 state grammar to this template family has been established. No Lean
verification or B06 return exclusion is claimed.

### Unrestricted shell preservation with an arbitrary suffix — N-R183

The N-R181 boundary extends from strict LO to every native reduction path that
starts and ends with exactly one hole. Let `a,b,d₁,...,dₖ` be closed and `c`
contain the unique hole in
`T = S a b c d₁ ... dₖ`. On the outer left spine there is exactly one
cross-slot redex: the three-argument prefix `S a b c`, at address `L^k`.
Contracting it duplicates `c`'s hole, so hole-count monotonicity prevents it
from appearing on a path whose endpoint still has one hole. Every other
redex lies wholly inside one of the displayed slots. A step inside a closed
slot keeps it closed; a step inside `c` that occurs on a one-hole path keeps
exactly one hole there. Induction on the path therefore preserves the whole
spine and the hole vector `(0,0,1,0,...,0)` for arbitrary finite suffix
length.

This strictly generalizes the unrestricted one-suffix shell argument N-R162.
It excludes one-hole endpoints with another outer shell or a different slot
for this entire source family, but says nothing about endpoints within the
same shell and does not classify `Pre*(G)`.

The bounded audit constructs one source for each suffix length 0–8, with
reducible terms in `a`, `b`, `c`, and every suffix slot. It checks every
redex address: exactly the core event leaves the one-hole carrier, and all
other events preserve the shell vector. This is exact finite corroboration,
not a proof for arbitrary terms. The argument is paper-level; pinned Lean
runtime loading remains blocked by the existing cap described under N-R161.

### First-origin projections after the forced duplication — N-R184

For the exact seed `source_term` already used by this checker, strict LO
contracts the core `c` redex at `L`, producing a two-hole term. Projecting
each origin separately means retaining that hole and replacing the other
hole by `S`. The two hole paths are `LLRRR` and `LRRRR`; both projected terms
have product-automaton state `(F3,G) = (3,3)`, whose G component is not
accepting. The checker now asserts these two paths, states, and rejection.

This only locates both projections outside G at the immediate contractum. It
does not show they are outside `Pre*(G)`: later one-hole paths may reach an
accepting state, and the projection criterion characterizes B membership via
`Pre*(G)`, not direct G membership. The result therefore refines the first
duplication boundary but does not resolve the B10 predecessor question or
provide a B06 origin map. The proof of the structural duplication is
paper-level; these exact term/state values are capped computational evidence,
not Lean verification.

### Exact bounded all-reduction cone from `f3Seed S` — N-R185

The initial checker version enumerated every native redex choice from the
exact one-hole source `f3Seed S`, deduplicating identical syntax, through 12
contractions. It reached 3,448 distinct terms across depths 0–12 (layer
counts `1,1,1,2,3,6,13,30,71,169,395,885,1871`) and checked 8,266 redex
edges. No leaf guard fired; the largest visited term had 363 leaves and 41
holes. Every visited term had joint `(F3,G)` state `(3,3)`, so none belonged
to G. N-R187 records the later depth-14 extension using the same replay file.

Both results are exhaustive only for their exact depth-bounded cones, not for
arbitrary path lengths; they give no non-reachability theorem and do not alter
the all-origin `Pre*(G)` criterion.

A depth-18 extension with the same 128 MiB / five-second caps, 50,000-node
ceiling, and 4,096-leaf guard returned no captured output after its process
handle disappeared. Its outcome is unknown and is not evidence. The checked-in
replay is deliberately the completed depth-12 audit only.

### Depth-14 extension of the exact cone — N-R187

The same checker now completes the all-redex cone through 14 contractions.
It visits 14,092 distinct terms with layer counts
`1,1,1,2,3,6,13,30,71,169,395,885,1871,3713,6931`, checking 40,178 redex
edges. No guard fires; maximum size is 546 leaves and 61 holes. All visited
terms still have state `(F3,G)=(3,3)`, with a complete frontier and no G hit.
This strengthens the bounded evidence only; the depth-18 follow-up remains
unresolved and contributes no result.

### Depth-15 extension of the exact cone — N-R188

The same exact all-redex audit now completes depth 15. It visits 26,329
distinct terms (depth-15 layer size 12,237), checks 80,498 redex edges, and
fires no 4,096-leaf guard. Maximum size is 654 leaves and 73 holes. Every
visited term remains at `(F3,G)=(3,3)` and the frontier is exhausted with no G
hit. This is the current finite bound only; it does not exclude longer paths.

### Exact two-projection reduction after the seed contraction — N-R190

Let `s = f3Seed S`. Its forced strict-LO step at `L` gives
`c = ((S S f3D) (S f3D)) S`, where each copy of `f3D` initially contains
the same hole occurrence copied by the contraction. The two occurrence
projections of `c` are `p_b` at hole path `LLRRR` (hole in the second slot of
the four-argument outer S spine) and `p_c` at `LRRRR` (hole in its third
slot). The existing Lean-checked `b10_g_predecessor_step_iff` and
`b10_g_predecessor_iff_all_occurrence_projections_any` give the exact
reduction

```text
B(s) <-> B(c),  B(c) <-> (B(p_b) and B(p_c)),  where B = Pre*(G).
```

Thus this source's predecessor question reduces to two specific one-hole
predecessor questions. Both projections have direct product state `(3,3)`,
so G rejects them immediately. The updated exact checker also confirms their
next strict-LO steps: `p_b` contracts at `L` to a one-hole term still at
`(3,3)` with hole path `LRLRR`; `p_c` contracts at `L` to a two-hole term
still at `(3,3)` with paths `LLRRRR` and `LRRRRR`. The first projection is a
second-slot case; the second is the protected third-slot shell from N-R183,
whose first shell-crossing step leaves the one-hole carrier. Neither direct
rejection nor these first steps classify either projection in `Pre*(G)`.

Replay, under the unchanged 128 MiB and five CPU-second caps:

```sh
ulimit -v 131072 -t 5
python3 -B problems/wolfram-s-combinator/search/examples/b10_address_product_filter.py
```

The exact output line is
`seed_projection_LO_successors=[('LLRRR', 'L', (3, 3), ('LRLRR',)), ('LRRRR', 'L', (3, 3), ('LLRRRR', 'LRRRRR'))]`;
the checker also verifies 32 strict-LO steps from each projection: all states
remain `(3,3)`, with final `(hole count, leaves)` equal to `(6,938)` and
`(88,938)`. The checker reports `all assertions passed`. The factorization is a source-
level application of the existing Lean theorems and the exact forced step;
it was not added as a new Lean declaration or independently replayed here.
Next classify `p_b` and `p_c` in `Pre*(G)` without extending the completed
seed cone.

### Capped occurrence-projection predecessor proof tree — N-R191

Date: 2026-12-22 UTC.

The existing checker now includes a bounded proof-tree probe for the two
N-R190 factors. At each one-hole node it first checks direct G acceptance;
otherwise it follows one exact strict-LO step, using the existing
step-invariance theorem, and decomposes the successor into all its
one-occurrence projections, using the existing arbitrary-occurrence
criterion. A rejected normal form closes a negative leaf; a collection of
accepted leaves closes a positive node. Exact syntax is memoized. This is a
proof search driven by the proved B-equivalences, not an all-redex reduction
cone.

Under the unchanged 128 MiB / five CPU-second limits, with at most 512
recursive calls, depth 40, and 4,096 leaves per term, the probe made 535 calls
(including cap hits), memoized 482 nodes, reached 74 direct G-accepted nodes,
and found no rejected normal form. Both original factors remained unknown.
This is neither a proof that they are in B nor a proof that they are outside
B. No limit was raised and no broader seed frontier was run. The next route
is a structural invariant or exact recurrence for this projection tree that
can close all siblings, rather than extending the bounded call/depth caps.

### Unsafe-origin obstruction in the projection tree — N-R194

Write `Unsafe(t)` for the existing Foundation predicate that a hole occurs
as a function child somewhere in a template. The already Lean-checked
`b10_g_predecessor_permanently_protected` gives the exact negative test

```text
SymbolicSteps(t,u) and Unsafe(u)  ->  not B(t),  where B = Pre*(G).
```

This is a direct consequence of `B(t) -> PermanentlyProtected(t)`, whose
definition excludes every unsafe descendant. For a safe one-hole source,
inspection of the contextual S rule gives a sharper first-event condition:
an unsafe successor can only be created by contracting a redex whose first
or second argument is exactly the hole (`S hole y z` or `S x hole z`). For
the first argument, the relative hole path changes from the prefix `LLR`
followed by the path inside `a` to `LL` followed by that path; for the
second argument it changes from `LR` followed by the path inside `b` to `RL`
followed by that path. A nonempty safe context ends in R, but when the
argument is exactly the hole the output
address ends in L and is unsafe. A hole in the third argument is copied with
prefix `LR` or `RR`, preserving its final direction. Steps disjoint from the
hole preserve its address. This local criterion is a paper derivation from
the definition, not a new Lean declaration.

The N-R191 proof-tree probe now checks this obstruction at every processed
one-hole node and closes such a node negatively. The replay command was:

```sh
ulimit -v 131072 -t 5
python3 -B problems/wolfram-s-combinator/search/examples/b10_address_product_filter.py
```

It completed with all assertions passed: 535 calls including cap hits, 482
memoized nodes, 74 direct G hits, zero unsafe memoized nodes, and both
original factors still unknown. Thus no first-dangerous event appeared in
the processed part of the proof tree; cap-hit calls were not evaluated, so
this gives no unbounded conclusion. Continue by seeking a structural
invariant that excludes both exact redex shapes from every relevant
projection branch, or by finding a concrete such event. Do not extend the
caps to chase it.

### First-dangerous-event edge audit — N-R195

The bounded checker now inspects the exact strict-LO redex selected at every
expanded safe one-hole node. For each edge `t -> u` it asserts
`(firstArgument(redex) = hole or secondArgument(redex) = hole) = Unsafe(u)`,
which is the local first-event characterization above. The existing 128 MiB / five-second
replay checked 408 such edges with zero mismatches and zero dangerous events;
the proof tree still had 482 memoized nodes, 74 direct G hits, and both
initial factors unknown. The remaining calls were cap hits. This is bounded
corroboration only: the all-context lemma remains paper-proved, and neither
factor is classified. The exact candidate obstruction is now precise: a
future structural proof must rule out a strict-LO step whose redex has the
unique hole as its first or second argument, or exhibit one beyond this
bounded tree.

### Redex-slot profile of the bounded projection tree — N-R196

The same 408 expanded edges split by the selected redex's three arguments
as follows: 196 redexes were disjoint from the hole, 36 had the hole in the
first argument, 51 in the second, and 125 in the third. None of the 36
first-argument events had the hole itself as the entire first argument, and
none of the 51 second-argument events had it as the entire second argument,
so none created `Unsafe`. Each third-argument event duplicated the hole and
fed the existing two-projection branch. These are counts for the capped
proof tree only; they neither bound later slot frequencies nor classify the
two factors. They identify the immediate structural target: explain why the
first-argument hole remains inside a nontrivial safe context at every LO
event, or find where that fails.

### Targeted arbitrary-redex search for the dangerous shape — N-R197

To test the exact obstruction outside the strict-LO projection tree, the new
`search/examples/b10_unsafe_origin_targeted.py` enumerates contextual
redexes from the two N-R190 occurrence projections and looks specifically
for a redex `S hole y z` or `S x hole z`. It uses depth-first
root/left/right redex order,
stopping at depth 15, 512 distinct origin-tagged terms, 8,192 expanded
edges, 4,096 leaves per term, or 100,000 total stored leaves. Before a state
is rejected by the state cap, each generated successor within the per-term
leaf cap is checked for the target shape.

The replay command was:

```sh
ulimit -v 131072 -t 5
python3 -B problems/wolfram-s-combinator/search/examples/b10_unsafe_origin_targeted.py
```

It found no dangerous redex after 2,823 expanded edges. It retained 512
states, reached processed depth 15, and stored 86,358 total leaves before
the state cap stopped it. The search was incomplete (`state-cap`), so this
does not exclude an unvisited path or classify either factor. The script
checks that any discovered dangerous redex contracts to `Unsafe`, giving a
direct negative certificate by protectedness. Next use the exact hole-path
transition law to seek a proof that the dangerous shape cannot arise from
these two roots, rather than raising the state cap.

### Correction to N-R194–N-R197 — N-R198

The earlier first-event statement omitted the case where the hole is exactly
the second argument of the contracted redex. In `S a b c -> (a c)(b c)`,
`b = hole` places the hole as the left child of `(b c)`, so that successor is
also `Unsafe`. The corrected criterion is that, from a safe one-hole source,
`Unsafe` is created iff the hole is exactly argument `a` or `b`. Updated the
strict-LO edge checker to test the disjunction and the targeted arbitrary-
redex search to check both shapes. Both capped replays pass: zero dangerous
events in the 408 expanded LO edges and no target in the incomplete
512-state search. This corrects the lemma; the bounded outcomes and the
unresolved status of both predecessor factors are unchanged.

### Address abstraction reaches the dangerous position — N-R199

For a contextual redex at address `q`, written
`(((S a) b) c) -> ((a c) (b c))`, a hole at relative address `r` moves as
follows: `q LLR r -> q LL r` when it is in `a`, and
`q LR r -> q RL r` when it is in `b`. A hole in `c` is copied to `q LR r`
and `q RR r`; a redex disjoint from the hole leaves its address unchanged.
These are the exact local address consequences of the rule. The first two
preserve one hole, while the third leaves the one-hole carrier.

Apply only the position transitions, without requiring that the indicated
redex actually exists. From the N-R190 second-slot projection address,
`LLRRR -> LLRR -> LLR`. From the third-slot projection, first contract the
displayed `c` position at `q=L`; its left-copy projection has address
`LLRRRR`, and the relaxed first-slot transitions give
`LLRRRR -> LLRRR -> LLRR -> LLR`. Every listed address still ends in `R`, so
these abstract prefixes remain safe. At `LLR`, the hole is exactly in the
first argument of a root redex if the required S-spine and siblings exist;
contracting that redex would create `Unsafe` and refute `Pre*(G)` by N-R194.

This does not exhibit an S reduction: the position abstraction forgets
whether each proposed redex has an S head and the required spine shape. It
shows that address strings alone cannot rule out the dangerous event for
either factor. The live proof obligation is now syntactic: prove the relevant
strict-LO path cannot realize `S hole y z` or `S x hole z`, or produce such a
redex. D02.5 adds no further filter here: the one-origin words are unary, and
the single c-slot duplication is an allowed copy in its relaxed word relation.
The local address equation and the finite relaxed chains are formalized and
kernel-checked in `B10AddressInvariant.lean` as N-R201. No theorem there lifts
an address edge to an actual symbolic reduction, and no computation was run;
both `Pre*(G)` factors remain unresolved.

### Lean-checked address footprint — N-R201

`B10AddressInvariant.lean` defines the left-to-right list of hole addresses,
with `false` for L and `true` for R. Theorem `b10_hole_addresses_root`
computes the exact source and contractum address lists for a root S
contraction: x moves from `LLR` to `LL`, y from `LR` to `RL`, and every z
address is copied to `LR` and `RR`. `B10AddressCopyStep` is the position-only
relation obtained from those slot maps. Theorems
`b10_second_projection_address_steps` and
`b10_third_projection_address_steps` check the N-R199 chains ending at `LLR`.
They establish paths in the relaxed address relation only.

The pinned local checker compiled `B10SingleMark` and `B10AddressInvariant`
with Lean 4.33.1 under the shared-cache lock:

```sh
flock /home/sguzman/Code/Math/lemora/.workspace/.stellix-lean.lock \
  bash scripts/check-lean-inner.sh B10SingleMark B10AddressInvariant
```

The root address theorem audits to `[propext]`; both finite address-chain
theorems audit to `[]`. The module log contains no `sorryAx`,
`Lean.ofReduceBool`, or `trustCompiler` hits. The standard Nix wrapper could
not start because Nix rejects this shallow worktree as a local flake input;
the inner checker used the existing workspace toolchain and Mathlib cache.
Two pre-existing elaboration errors in `B10SingleMark.lean` were repaired
without changing theorem statements: the impossible left-step case is now
eliminated explicitly, and the neighborhood pair equality uses `Prod.ext`.
The two B10 predecessor factors remain open; the formalized address relation
does not prove that its abstract edges occur in either term's reduction cone.

### Duality handoff review — N-R202

The duality dossier does not advance either B10 predecessor factor. A
single-origin projection has a unary marker word, so D02.5's segmented
condition reduces to count monotonicity. This does not strengthen the current
N-R190 factorization. Separately, the certified B06 macros admit a paper-level
D02.5 lift by appending two inert caller holes, but both endpoints retain
marker word `01`; the result is sound and nonseparating. Four existing B06
theorems compose a finite selector node or supplied-bit dispatcher residual
with one state step when the selected continuation is already supplied as a
B06 state: `archiveCounterStackSelectorLeftNode_then_state_step`,
`archiveCounterStackSelectorRightNode_then_state_step`,
`archiveCounterStackBitDispatcher_zero_then_state_step`, and
`archiveCounterStackBitDispatcher_one_then_state_step`. They do not encode a
recursive selected tree output as a B06 state or compute a dispatcher bit from
the state. Exact-cycle exclusion remains compatible with B06's history-growing
paths. This correction is recorded as N-R206; the dossier's claims remain
paper proofs with bounded corroboration, not Lean-verified or
novelty-established results.

### Lean-checked first-dangerous-step criterion — N-R203

`B10UnsafeStep.lean` formalizes the corrected N-R198 criterion. The
inductive relation `B10DangerousStep` is indexed by the particular
`SymbolicStep` derivation, so a context step cannot be confused with another
redex that happens to have the same source and target. Its root cases mark a
hole as exactly the first or second argument of the contracted S redex; its
left/right constructors retain the contraction location through the context.
The theorem `b10_unsafe_after_step_iff` proves that, from a safe source, the
successor is unsafe exactly in those cases. The theorem
`b10_protected_step_not_dangerous` gives the corresponding one-step exclusion
for a permanently protected source.

The pinned local checker compiled the module with Lean 4.33.1 under the
existing shared-cache lock:

```sh
flock /home/sguzman/Code/Math/lemora/.workspace/.stellix-lean.lock \
  bash scripts/check-lean-inner.sh B10UnsafeStep
```

All three theorem audits are `[propext]`; no forbidden axiom hit occurred.
This local characterization does not show that a dangerous contraction is
reachable from either N-R190 projection, and it does not decide either
`Pre*(G)` factor. No search or limit change was made.

### Lean-checked N-R190 factorization — N-R205

`B10N190Factors.lean` packages the exact source step from N-R190, computes
the two one-hole occurrence projections of the contractum, and proves the
conjunction equivalence

```text
b10GPredecessor b10N190Source
  <-> b10GPredecessor b10N190SecondProjection
      and b10GPredecessor b10N190ThirdProjection.
```

The pinned Lean 4.33.1 inner checker passed under the existing shared-cache
lock. The source-step audit is empty and the projection-shape audit is
`[propext]`; the predecessor-factor theorem inherits the existing projection
criterion's classical/reflection dependencies. The checker reported no
forbidden axiom hits. This theorem formalizes the exact N-R190 reduction; both
factors remain open, and no search or resource limit changed.

### Exact next split of the third-slot factor — N-R207

The third-slot N-R190 factor has a forced strict-LO step at its left spine.
The root S contraction duplicates the marked third argument, and the
contractum has exactly two one-hole occurrence projections. The new Lean
theorems in `B10N190Factors.lean` establish the exact reduction

```text
b10GPredecessor b10N190ThirdProjection
  <-> b10GPredecessor b10N190ThirdLeftProjection
      and b10GPredecessor b10N190ThirdRightProjection.
```

The pinned single-module checker passed under the existing shared-cache lock
and unchanged resource limits. The concrete step theorem has no axioms; the
projection-list theorem audits to `[propext]`; the predecessor recurrence
inherits the existing projection criterion's classical/reflection
dependencies. No forbidden axiom hit occurred. This is an exact next
branching equation only; neither child is classified and no search was run.

### Direct states after the third-slot split — N-R209

The two children in the N-R207 recurrence both have exact G-algebra state 3
under `symbolicEval 0 1 gOp`. The fixed acceptor rejects state 3, so neither
child is a direct G witness. `B10N190Factors.lean` proves both state equations
and rejections in Lean; each declaration audits to `[propext]`.

This only rules out a zero-step witness. It does not exclude positive-length
paths from either child to G, so the N-R207 `Pre*(G)` conjunction remains
unresolved. The pinned single-module checker passed under the existing shared
cache lock; resource limits and search bounds were unchanged.

### Second split of the third-slot factor — N-R210

The two one-hole children from N-R207 each expose a top-level S redex. Their
exact contractions are represented by `b10_n190_third_left_next_step` and
`b10_n190_third_right_next_step` in `B10N190Factors.lean`. Step invariance
therefore refines the third-slot factor's predecessor condition to the
conjunction of `Pre*(G)` for the two named grandchildren.

Both grandchildren also have exact direct G-algebra state 3, and the fixed G
acceptor rejects that state. These declarations passed the pinned
single-module Lean check under the shared-cache lock. The root-step proofs are
axiom-free; direct state and rejection audits are `[propext]`; the recurrence
inherits the projection criterion's classical/reflection dependencies. This
rules out only direct acceptance at these grandchildren, not a positive-length
path to G. No search or resource limit changed.

### Unary next factor of the second N-R190 projection — N-R211

The second N-R190 factor has an exact left-spine contraction. Its contractum
contains exactly one marked occurrence, so
its single-hole occurrence projection is the contractum itself. The new
`b10_n190_second_factor_step_reduction` theorem therefore reduces
`b10GPredecessor b10N190SecondProjection` to the same predicate on
`b10N190SecondContractum`, with no branching.

The contractum evaluates to G state 3 and is rejected by the fixed acceptor.
The exact step is axiom-free; the occurrence-projection shape theorem audits
to `[propext]`; the predecessor equivalence inherits the existing projection
criterion's classical and reflection dependencies; the state and direct
rejection audits are `[propext]`. The pinned single-module checker passed
under the existing shared-cache lock. This removes the second factor's
zero-step G case but leaves positive-length reachability unresolved. Its
unary origin word is unchanged by the contraction, so D02.5 contributes only
the already-known nondecreasing-count condition. No search or resource limit
changed.

### Lean-checked exact-cycle exclusion — N-R212

`b10_symbolic_no_nonempty_cycle` proves that for marked templates `t` and
`u`, a `SymbolicStep t u` followed by any finite `SymbolicSteps u t` is
impossible. Erasing holes maps the path to the ordinary S-term relation.
Leaf monotonicity forces equal size on every step of a returning path, while
`equal_size_depth_decreases` makes the first step strictly lower `depthSum`;
the return path cannot restore it.

The pinned Lean 4.33.1 single-module check passed under the existing
shared-cache lock. The theorem audits to `[propext, Quot.sound]`, with no
forbidden axiom hit. This kernel-checked result formalizes the exact-cycle
consequence of the duality dossier for the B10 template carrier. It does not
classify either N-R190 `Pre*(G)` factor: those ask for finite reachability to
G and need not return to their source. It also gives no obstruction to
history-growing B06 paths. No search or resource limit changed.

### Address and product-state screen for both N-R190 factors — N-R213

I extended `search/examples/b10_address_product_filter.py` to combine the
N-R165 position-only address relation with the exact joint F3/G state
recurrence for one-hole templates. The N-R190 second-slot factor starts at
address `LLRRR`; its relaxed closure has 20 addresses. At 10 of them, the
exact state set for all one-hole templates at that address contains an
F3-state-3, G-accepted pair. The third-slot factor starts at `LRRRR`; its
closure has five addresses, and four have such a compatible pair. The
checker records the full address-to-accepted-state profiles.

This rules out the combined address-closure/product-state screen as a
separator for either factor. It does not provide a reduction witness: address
closure forgets whether the necessary S redex exists, and the product-state
recurrence ranges over all sibling terms independently of a path. Thus no
`Pre*(G)` membership conclusion follows. The next proof must retain
syntax-sensitive redex or sibling information.

The updated checker passed under the existing `ulimit -v 131072 -t 5` cap:

```sh
bash -c 'ulimit -v 131072 -t 5; exec python3 -B problems/wolfram-s-combinator/search/examples/b10_address_product_filter.py'
```

The output reports 37 closed and 21 one-hole product states and ends with
`all assertions passed`. This is exact finite evidence for the specified
abstract closures, not Lean verification or a term-reachability search. No
search bound or resource limit changed.

### Third-hole shell product states — N-R216

The finite bottom-up annotation closure now records the joint `(F3,G)` states
of all exact four-slot shells `S a b c d` with one hole in each possible
single slot. The third-slot shell has exactly two product states, `(3,3)` and
`(19,3)`. Both are rejected by the fixed G acceptor. The first, second, and
fourth-slot shell state sets are also asserted in
`search/examples/b10_address_product_filter.py` as controls. The same table
continues to show zero one-hole-preserving strict-LO edges from the third-slot
shell; the other slot controls have accepting successor examples.

This exact finite annotation image combines with N-R183's paper-level shell
preservation argument to rule out a G-accepted endpoint along a path that
starts in this shell and remains one-hole throughout. It does not classify
`b10N190ThirdProjection`: a predecessor witness may duplicate the hole and
leave the one-hole shell family. A candidate Lean formalization of the
all-reduction one-hole endpoint invariant is in `B10N190Shell.lean`, but it is
not verified. Pinned checker retries and a direct use of Lean 4.33.1 with the
existing Mathlib cache terminated with
`libc++abi: ... failed to create thread` and produced no theorem diagnostics
or `.olean`; both used the existing 1.5 GiB,
60-second, single-thread limit, and the retry also used a 1 MiB stack. No
resource limit was increased. The bounded table check passed under the
existing 128 MiB/five-second cap; no `Pre*(G)` classification follows.

### Non-LO inner split of the third-right factor — N-R219

Write `h = f3D` and `b = b10EraseHoles f3D`. The N-R190 third-right
projection is

```text
R = S (S b) (b (S h)) S.
```

Besides the root strict-LO redex, it has a distinct redex at address `LR`:
`b (S h)`, where `b = S f3P (S S)`. Contracting that redex copies `S h`
into the two result arguments and gives

```text
S (S b) ((f3P (S h)) ((S S) (S h))) S.
```

Its two single-occurrence projections retain the hole in the first or second
copy respectively. Applying the existing `b10_g_predecessor_step_iff` and
all-occurrence-projection equivalence gives the exact source-level recurrence
`B(R) ↔ B(P₀) ∧ B(P₁)`, where `B = Pre*(G)`. This is a paper application of
the existing Lean-checked results; no new Lean declaration was added.

The capped checker asserts that the inner redex is in the second argument of
the top redex but is not selected by strict LO, and checks the exact
projection paths and annotations. Both projections have `(F3,G)=(3,3)` and
are safe. Their next strict-LO step is at the root; each resulting one-hole
term also has `(3,3)` and is safe. Thus this non-LO split is a distinct exact
recurrence but provides no direct G witness or unsafe descendant. The
`Pre*(G)` factors remain unresolved.

Replay under the existing `ulimit -v 131072 -t 5` cap passed with
`all assertions passed`. This is exact finite syntax/table evidence, not a
Lean replay of the new recurrence and not an unbounded predecessor result.
No resource limit changed.

### Complete one-step split audit of the N-R219 projections — N-R220

The two new N-R219 factors have only the following contextual redexes:

| Factor | Redex address | Hole slot | One-hole projections of contractum |
| --- | --- | --- | --- |
| `LRLRRRR` | root | second | `RLLRRRR` |
| `LRLRRRR` | `LRL` | third | `LRLLRRRR`, `LRLRRRRR` |
| `LRRRRRR` | root | second | `RLRRRRR` |
| `LRRRRRR` | `LRL` | off-origin | `LRRRRRR` |

Every projected contractum in this exhaustive local table has product state
`(3,3)`, is safe, and is rejected by direct G acceptance. By the existing
one-step invariance and occurrence-projection theorem, these contractions
give equivalent `Pre*(G)` conditions for the source factor and the conjunction
of its one-hole contractum projections. The table therefore finds neither a
one-step G witness nor an immediate Unsafe obstruction for either N-R219
factor. It does not cover descendants beyond one contraction and does not
classify either factor.

The checker asserts the complete redex list and table under the unchanged
128 MiB/five-second cap; `all assertions passed`. The recurrence use of the
existing Lean theorems is source-level only; no new Lean declaration or
independent Lean replay was added.

### Depth-two all-redex audit below the N-R219 split — N-R222

Extended the same checker through two contraction levels below each N-R219
one-hole factor. At each first contraction it projected every occurrence in
the contractum, enumerated every contextual redex in each resulting one-hole
child, then projected every occurrence of each second contractum. The exact
summary asserted by the script is
`(positive_witnesses=(), unsafe_events=(), terminal_states=((3,3),(3,25)))`.

No first redex has the branch-complete direct-G witness needed to discharge
all occurrence projections. No terminal projection is `Unsafe`. State
`(3,25)` does occur at this depth, so individual projection branches can hit
G even though none of the complete conjunctions proves `Pre*(G)` for either
factor. The existing one-step and occurrence-projection equivalences justify
the conjunction reading at this finite depth; they do not turn the table into
an unbounded predecessor classification.

The checker asserts the exact summary and passes with `ulimit -v 131072` and
`ulimit -t 5`. No Lean declaration or replay was added, and no resource limit
changed.

### Depth-five all-redex predecessor proof-tree audit — N-R224

The next audit starts from the two N-R219 one-hole factors
`LRLRRRR` and `LRRRRRR`. At each one-hole term, the finite proof-tree search
first accepts a direct G state; otherwise it tries each contextual redex and
requires every one-occurrence projection of that contractum to have its own
proof tree within the remaining depth. A separate closure follows every
redex and every occurrence projection through five contractions and checks
the `Unsafe` predicate at every level.

| Contraction depth | Distinct one-hole terms | Product-state image |
| ---: | ---: | --- |
| 0 | 2 | `{(3,3)}` |
| 1 | 5 | `{(3,3)}` |
| 2 | 11 | `{(3,3),(3,25)}` |
| 3 | 31 | `{(3,3),(3,25)}` |
| 4 | 98 | `{(3,3),(3,25)}` |
| 5 | 313 | `{(3,3),(3,25)}` |

No Unsafe projection occurs, and neither root has a branch-complete direct-G
proof tree within five contractions. The search memoizes 394 noncached calls.
State `(3,25)` remains an accepted individual projection; it never suffices
for all children of the required conjunction within this horizon. This is a
bounded miss only. It establishes neither nonmembership in `Pre*(G)` nor a
uniform invariant for later levels.

Reproduce under the unchanged cap:

```sh
ulimit -v 131072 -t 5
python3 -B problems/wolfram-s-combinator/search/examples/b10_address_product_filter.py
```

The exact asserted result is
`((('LRLRRRR', None), ('LRRRRRR', None)), (), ((0,2,{(3,3)}), (1,5,{(3,3)}), (2,11,{(3,3),(3,25)}), (3,31,{(3,3),(3,25)}), (4,98,{(3,3),(3,25)}), (5,313,{(3,3),(3,25)})), {(3,3),(3,25)}, 394)`;
the checker ended with `all assertions passed`. This remains exact finite
computational evidence, not a Lean theorem.

The isolated formalization draft is `B10N190InnerSplit.lean`. Its intended
claims are the exact `LR` symbolic step, its two occurrence projections, the
`Pre*(G)` conjunction, and the two direct product states. The pinned checker
failed before producing theorem diagnostics or an `.olean` with
`libc++abi: ... failed to create thread`; a direct pinned Lean `--version`
start and a one-CPU-affinity startup diagnostic failed the same way. The file
is explicitly marked as a draft and no declaration from it is kernel-
verified. The existing `B10N190Factors.olean` predates its current source, so
it was not used as an import for this attempt.

### Cross-lane duality and constructive review — N-R225

The D02.5 word-copy criterion still does not advance either N-R190 factor:
their origin word is unary, so it contributes only hole-count
nondecrease. It applies soundly to certified suffix-preserving B06 macros
when two caller slots are marked, but both ends have word `01`; this cannot
separate the completed positive-stack boundary from a counter-payload
candidate. The active closed B06 core has no current origin-preserving
embedding into the B10 template carrier.

I source-reviewed constructive C-R118/C-Q026: the completed boundary proof's
exact-path functionality and 2-or-3 versus 4 active-payload spine arity
comparison have no visible gap, but they do not cover macro interiors.
C-R119/C-Q027's path split and suffix order also check out. The existing
C-R116 local offset-16 result can be composed after growth boundaries with
at least six rounds because the resulting level list begins with six 3s.
This is a source-level reuse opportunity only. The combinator-duality
selectors and semantic duality remain paper proofs with bounded corroboration;
the cycle obstruction does not rule out history-growing B06 paths. No B10
membership result follows. No replay or search was run for this review.

### Exact common-reduct screen for the N-R190 terms — N-R227

To test whether the checked joinability lemma could relate the two unresolved
one-hole factors, I enumerated all contextual redex choices from four exact
roots: `f3Seed`, `f3Seed S`, and the N-R190 second- and third-slot
projections. The factor roots are reconstructed by the exact contraction of
`f3Seed S` at `L` followed by the two single-occurrence projections at
`LLRRR` and `LRRRR`.

Each closure is the complete direct-reduct ball through seven contractions,
using arbitrary contextual S redexes, with exact syntax and hole labels.
The depth counts were:

| Root | Terms at depths 0–7 | Total terms | Redex edges expanded |
| --- | --- | ---: | ---: |
| `f3Seed` | 1, 1, 1, 1, 1, 1, 1, 1 | 8 | 7 |
| `f3Seed S` | 1, 1, 1, 2, 3, 6, 13, 30 | 57 | 76 |
| N-R190 second factor | 1, 1, 2, 3, 6, 13, 30, 71 | 127 | 193 |
| N-R190 third factor | 1, 1, 2, 3, 6, 13, 30, 71 | 127 | 193 |

All six pairwise intersections between these four depth-seven balls are
empty. Therefore none of these pairs has a common reduct reachable within
seven contractions on each side. In particular, the finite-radius screen
found no join to `f3Seed`, `f3Seed S`, or between the two factors. A longer
join may still exist. This result does not classify either factor in
`Pre*(G)`; it tests only a possible short use of the existing
joinability-invariance lemma.

The reproducible checker is
`search/examples/b10_n190_joinability.py`. It has per-root guards of 256
distinct terms, 1,800 expanded edges, and 4,096 leaves per term; none fired.
Replay under 128 MiB / two CPU seconds:

```sh
ulimit -v 131072 -t 2
python3 -B problems/wolfram-s-combinator/search/examples/b10_n190_joinability.py
```

The checker asserts the four depth profiles and all six empty intersections.
This is exact bounded computational evidence, not Lean verification or an
unbounded non-joinability result.

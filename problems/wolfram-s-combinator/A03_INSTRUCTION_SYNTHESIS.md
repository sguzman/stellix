# A03 — instruction synthesis, initial continuation probe

Status: active, 2026-12-02. A02 is closed at its restricted macro-interface
criterion; this note begins A03 and does not claim a Minsky instruction.

## SSS payload peel through the third zero cycle (2026-12-02)

Lean now proves a reusable three-step strict-LO trace for arbitrary terms
`c,d,y,z` and any appended suffix:

```text
SSS (S c d) y z  ->LO^3  c y (d y) (S (S c d) y) z
```

The new theorem `sss_control_peel_s_payload_suffix_lo` composes the two-step
SSS expansion with the suffix-stable S-continuation push. Its axiom audit is
`propext, Quot.sound`; no `sorryAx` or `trustCompiler` occurs. In the
re-armed state this specializes to a further three-step SSS state with payload
`b zero`, right control `d`, and zero control `S zero`, while prepending
`(B step) zero` to the existing archive. `sss_zero_cycle_lo` proves that
specialization, also with `propext, Quot.sound`.

The pinned Rust executable and targeted test pass exact syntax comparisons:
64 specialized cycle cases (16 `(b,d)` pairs and suffix lengths 0--3) and
1,024 generic peel cases (256 control quadruples and suffix lengths 0--3).
The full executable also reconfirmed the prior 1,280 decrement, 1,280 full
descent, 256 zero-boundary, 64 re-arm, and 512-step bounded re-entry checks.
These establish reusable local transition identities only. The changed
payload/control pair still has no proven counter interpretation, and the
result is not an increment, Minsky transition, or universality proof.

Composition test: set `lift = S SSS` and choose both zero-control terms to be
`lift`, so `zero = lift lift`. After the first zero peel, the new payload is
`lift zero`, again of the exact shape `S SSS zero`. Lean composes the peel
lemma once more as `sss_zero_double_cycle_lo`: six contractions from the
re-armed configuration yield another SSS state with payload
`lift (lift zero)`, right control `zero`, and zero control
`S (lift zero) (lift (lift zero))`. Four Rust exact-residual checks cover
suffix lengths 0--3. The third peel is also enabled: the double-cycle payload
is `lift (lift zero) = S SSS (lift zero)`, so `sss_zero_triple_cycle_lo`
instantiates the generic theorem once more. Four Rust cases verify the exact
nine-step path from re-arm through all three peels. The resulting payload is
`zero p2` (where `p2 = lift (lift zero)`); Lean proves it has three spine
arguments and cannot equal any exact two-argument payload `S c d`. Thus the
same peel lemma does not directly give a fourth transition. This is a shape
obstruction to this exact schema, not a claim that the full LO orbit stalls:
the extra argument may be consumed by subsequent reductions.

The initial local evaluator followed the exact post-third-peel residual for 64
steps, reaching 2,524 leaves and 71 redexes. The horizon was extended to 256
because path depths kept rising. That run again reached its horizon without a
normal form or the 2,000,000-leaf cap, at 13,444 leaves and 247 redexes. All
256 selected redex addresses were left-only. The selected redex path depth began
`11, 10, 12, 13, 12, 13, 14, 13, 14, 15, 14, 16` and ended
`128, 129, 130, 129, 131, 132, 131, 132, 133, 132, 134, 135`.

The run also checked the finite phase signature
`(spine_args(x), spine_args(y), spine_args(z))` of each selected redex
`S x y z`. No exact period from 1 through 64 matched throughout the 256-step
trace. This rejects only that small finite-period description of this sampled
signature; it is not evidence against every recurrence, and it proves neither
unbounded growth nor universality. The rising path depths remain a single
instance observation.

Next: use B02 to compare alternative counter representations against the
verified SSS decrement and re-arming transitions. Retain this post-peel trace
as a bounded diagnostic; do not enlarge its horizon again unless a concrete
recurrence or decoder hypothesis predicts a discriminating test.

## Verified A02 boundary

`A01Selector.lean` now defines a strict root-priority `LOStep`. Its
`HeadStepSafe` relation records the root guard needed at every left-spine
descent. A head-`S`, at-least-three-spine-arguments invariant proves those
guards survive arbitrary substitution. Lean proves both adapter traces after
the `S` / `S S` continuation substitution as strict `LOSteps`, then lifts
them through `F_r(t) = S r t` for every `r` with a `NoRedex` certificate.
The trace returns the exact zero payload or the positive predecessor payload;
the frame retains its literal register field. This is a quantified
one-register conditional-decrement selector, not a full machine instruction.

The generic frame-lifting lemmas are axiom-free. The final framed selector
traces report `propext` and `Quot.sound` through the current proof
dependencies; there is no `sorryAx`. The checked command was:

```sh
nix develop -c bash -c 'cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures && lake env lean /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/A01Selector.lean'
```

## First A03 hypothesis: self-dispatch decrement

Let the A02 macro be `S T_n S (S S)`. Append one common closed S-tree
continuation `z`, obtaining `S T_n S (S S) z`. Search for a later dispatch
state on the leftmost-outermost trace:

```text
zero:     S T_0     a0 b0
positive: S T_(n-1) a+ b+
```

The pair `(a0,b0)` must be fixed on the zero input, `(a+,b+)` fixed for all
positive inputs, and the two pairs must differ. A hit would be a small
conditional-decrement self-loop with branch-specific control continuations.
This tests one concrete A03 calling convention; it is not a complete program
encoding or proof of instruction composition.

The Rust example
`search/examples/a03_decrement_continuation.rs` enumerates all 65 closed
binary S-trees with one through six leaves as `z`. For each candidate it
checks inputs `n=0..4`, scans strict leftmost-outermost steps for the next
exact `S T_k a b` dispatch with the expected counter, and requires stable
continuation pairs on each branch. Caps are 4,096 reductions and 65,536 leaves
per trace. The pinned local `.#search` Nix shell compiled and ran it. Result:

```text
a03_self_dispatch_decrement_candidates=65 max_leaves=6 inputs=0..4
expected_next_counter=0_or_n_minus_1 step_cap=4096 leaf_cap=65536
exact_branch_pair_hits=0 resolved_nonhits=65 unresolved_step_cap=0
unresolved_leaf_cap=0
```

The corrected observer stops at the first exact three-argument S-headed
dispatch, regardless of its counter field, then compares that field literally
with the required tower. It never skips a wrong counter in search of a later
match. All 65 candidates were resolved as nonhits, with no step or leaf cap
hit. Thus this bounded grammar has no common continuation producing the
specified self-dispatch decrement on inputs 0..4; it is not a general
impossibility result. For controls `z=S`, `z=S S`, and `z=T_0`, a next
dispatch appeared after 8 steps at zero and 4 steps on inputs 1 and 2, but its
counter field did not equal the required `T_0` / `T_(n-1)`.

An earlier observer only recognized counters through `T_4` and continued past
unrecognized dispatches; its all-cap output is superseded and must not be used
as evidence. The committed code and this note preserve the corrected run; do
not repeat the same bounds. The next probe should change the representation or
use the symbolic/hash-consed engine, not rerun this tree grammar.

## Next concrete action

Keep A03 active. The passive nested frame and direct small-control
continuation grammar are now precisely limited. Search a different shape in
which a partial frame is applied to an extra argument and the reduction
actively reconstructs a new decoded state. Seek one successor and one
conditional-decrement macro with an explicit backward control edge. Do not
repeat the 64-control grammar at larger bounds without a new decoder or a
specific reason to expect those caps contain a hit.

## Nested passive-frame scaffold (2026-12-01)

Lean now defines `passiveRegisterPair r label body` as
`S r (S label body)`. For normal `r` and `label`, every strict
leftmost-outermost trace of `body` lifts through both frames. The encoding of
the ordered triple `(r, label, body)` is injective, so fields can be decoded
uniquely at the syntax level. `passiveRegisterPair_lo_steps` is axiom-free;
the injectivity theorem depends only on `propext`. The local pinned-Nix Lean
command above exited successfully, and these declarations have no `sorryAx`.

This does not yet give a transition that changes either field, nor prove that
an encoded label remains inert under arbitrary substitution. In particular,
`NoRedex` is a required premise for both stored fields. This result supplies
the formal storage shell only; the next search must discover an update/dispatch
term and verify that its fields satisfy the frame hypotheses on every branch.

### Exact one-step limitation

Lean also proves a decomposition theorem for every single strict-LO step
starting at the nested frame. Under `NoRedex r` and `NoRedex label`, a step
from `S r (S label body)` must be of the form
`S r (S label body) -> S r (S label body')`, where `body -> body'` is itself
one strict-LO step. The analogous one-field lemma is also proved. These
decomposition theorems and the generic frame-lifting theorem have no axioms.
The exact audit command above exited successfully and printed no `sorryAx`.

This proves the two fields cannot be changed by an individual reduction that
stays within this passive-frame shape. It rejects the idea that the frame by
itself supplies mutable label/counter registers; it says nothing about terms
that apply the partial frame to an extra argument and actively reconstruct a
new state. That is the revised A03 target: synthesize an explicit transition
whose output re-enters a decoded state representation, with branch-specific
Lean traces and no unproved register-normality assumptions.

## Branch-specific continuation probe (2026-12-01)

The common-continuation search above left open whether distinct zero and
positive selector branches could produce the next dispatch. The follow-up
`search/examples/a03_branch_continuations_dag.rs` varies three closed terms:
the zero branch continuation, positive branch continuation, and a shared next
argument. Each term ranges over all four closed S trees with at most three
leaves, giving 64 ordered triples. For inputs `n=0..3`, the first subsequent
top-level dispatch must be exactly `S T_0 a0 b0` at zero and
`S T_(n-1) a+ b+` for positive inputs; each branch's continuation pair must
be stable across its tested counters, and the two branch pairs must differ.

The hash-consed evaluator applies strict leftmost-outermost reduction at the
selected tree occurrence while sharing immutable subterms in its DAG. Its
targeted differential test checks all 64 triples and inputs `0..3` for up to
eight steps against a separate tree-reduction implementation; it passed. The
pinned local command was:

```sh
nix develop .#search -c cargo test --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_branch_continuations_dag
```

The search was run with 8,192 LO steps, 4,194,304 unfolded leaves, and
2,000,000 DAG nodes per candidate. Result: 0 hits, 12 resolved nonhits, 4
unresolved leaf-cap candidates, and 48 unresolved node-cap candidates, out of
64. No candidate hit the step cap. The pinned local command was:

```sh
nix develop .#search -c cargo run --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_branch_continuations_dag
```

A first DAG run incorrectly shared one node cap across all candidates and was
superseded by the per-candidate run; it is not evidence. The final search is
still bounded-inconclusive because most candidates exhausted the node budget.
Do not expand these same bounds again without a new mathematical filter.
The concise cap/evidence/revisit record is
`dead-ends/A03-branch-specific-small-controls.md`.

## Reopened A03 architecture: tower two-continuation dispatch (2026-12-01)

A02 proved a new uniformly quantified adapter. Let inert continuation markers
be `x = hole 0` and `y = hole 1`, put `s_x = S x`, `p_k = T_k s_x y`, and
`q = s_x (B s_x) y`. Strict LO gives

```text
T_(k+1) s_x y  ->LO^3  x p_k (y p_k)
T_0     s_x y  ->LO^5  y q (s_x y q)
```

The output head is `x` for positive and `y` for zero, and each continuation
has two spine arguments. Lean proves both traces, the two head equations,
equal call arity, marker counts (positive `(3,3)`, zero `(5,4)`), and the
positive trace inside the passive outer register frame. These results use
only `propext` and `Quot.sound` in the audited declarations; no `sorryAx`.
The Rust example checks the positive formula for 80 closed continuation pairs
through levels 1–5 and the nested `B`-frame recurrence through level 8; its
three targeted tests pass. Details and the limitation are in
`A02_CALLING_CONVENTION.md` and `paper/b02-tower-iterator.tex`.

This reopens A03 because there is now a branch-specific, equal-arity decoder,
which the prior continuation grammars did not use. It still does not isolate
the continuations: positive `p_k` occurs in both `x p_k` and `y p_k`, and the
second application may be visited by full LO after the first becomes normal.
The immediate transition test is therefore not simply “find x/y.” Specify a
decoded target configuration containing (PC, active counter, other counter,
garbage), then test whether the `x p_k` side can create one valid next state
while keeping `y p_k` in a certified inert garbage field; separately require
the zero branch to enter the correct zero-target PC with the same passive
other-counter frame. Reject any candidate that erases the dormant branch by
an implicit K/I assumption or lets it execute before the macro boundary.
Once this one-counter transition is exact, extend it to a backward label edge
and then a second counter. The older finite A03 search counts remain bounded
inconclusive and are not repeated at larger limits.

### Small zero-boundary identity check

`search/examples/a03_zero_boundary.rs` tests whether the zero payload
`q=(S x)(B(S x))y` equals the positive predecessor `p_0=T_0(S x)y`, first
literally and then by strict-LO normal form when both terms normalize. The
four closed S trees through three leaves for each continuation give 16 pairs.
At 256 contractions and 65,536 leaves: raw equality 0, equal normal forms 0,
one pair with two different normal forms, 15 step caps, and no leaf caps. The
Rust accounting test passes. This is exact for literal equality in that
grammar and bounded-inconclusive for normalized equality; it does not reject a
non-identity decoder. Full evidence and the pinned command are in
`dead-ends/A03-zero-boundary-small-controls.md`.

The next useful change is to make the state decoder tolerate distinct zero
and positive-boundary terms, not to raise the same uniform step cap. Track the
dormant `y p_k` branch as explicit garbage and prove it cannot be evaluated
before the selected positive transition reaches its next configuration.

## Active-frontier push theorem (2026-12-01)

The two-argument dispatch has an exact next step that exposes the selected
continuation at the active left edge. For arbitrary S-trees `a,b,c,d`, define
`step = S (S a b)` and `zero = S c d`. Then Lean proves strict-LO paths

```text
T_(k+1) step zero ->LO^4 a p_k (b p_k) (zero p_k)
T_0     step zero ->LO^6 c q   (d q)   (step zero q)
```

where `p_k = T_k step zero` and `q = step (B step) zero`. The first three
positive contractions and first five zero contractions are the existing A02
dispatch theorem; the final contraction fires the selected continuation
`S a b` or `S c d` and leaves the other branch as the rightmost argument.
The new declarations are `s_continuation_push_lo`,
`tower_positive_s_control_push_lo`, `tower_zero_s_control_push_lo`, and their
normal passive-register frame lifts. The documented pinned Lean command
compiled the file and printed the axiom audit: these declarations depend only
on `propext`, with no `sorryAx` or `trustCompiler`.

The new Rust example `search/examples/a03_garbage_frontier.rs` checks the
exact residual syntax using the library's strict leftmost-outermost redex
selection. It covers all 256 ordered quadruples of closed S controls from the
four trees with at most three leaves, and positive tower levels `k=0..3`:
1,024 positive cases in exactly four steps and 256 zero cases in exactly six
steps. The pinned Nix test and executable both pass. These bounded executions
corroborate the symbolic formulas; the universal traces are the Lean result.

This is an active-frontier rewrite, not yet a machine transition. The trailing
`zero p_k` and `(step zero) q` terms are retained arguments; they are not
proved inert and may later become reducible under LO. No counter update,
program-label update, second-register preservation, or halting observation
has been established. The next experiment should search for continuation
controls whose exact pushed residuals re-enter a decoded configuration while
retaining the trailing term in an explicit garbage field, and test the same
decoder on zero and positive branches.

### Suffix-preservation lemma (2026-12-01)

Lean now proves that the continuation-push contraction remains the strict-LO
step after appending any finite left-associated argument suffix. The generic
lemma `loSteps_lift_over_argument_suffix` lifts a guarded LO step through
such a suffix when the source already has at least three spine arguments;
`appended_term_not_root_redex` supplies the root-redex exclusion needed at
each added argument. The specialization `s_continuation_push_suffix_lo`
therefore covers arbitrary suffix terms, including reducible garbage. Its
axiom audit reports only `propext` and `Quot.sound`, with no `sorryAx` or
`trustCompiler`.

The Rust example now checks 64 ordered control triples across suffix lengths
0–8, for 576 exact one-step residual comparisons; its regression test passes.
This certifies that suffix arguments do not preempt the selected continuation
push. It does not prove the suffix is inert after that contraction, nor does
it establish a decoded machine transition.

## Three-S positive descent with an archived suffix (2026-12-02)

The activation probe tested the actual trailing branch, rather than replacing
it by an inert hole. For each of the 256 ordered quadruples `(a,b,c,d)` of
closed S trees with at most three leaves, it started from the positive pushed
residual at levels `k=1,2,3` and from the zero pushed residual. It followed
strict LO for up to 128 contractions, declaring the tail untouched only when
the selected redex stayed strictly inside the active left prefix. A root
contraction (which consumes the tail as an S argument) or a redex inside the
tail ended that case; the per-reduction leaf cap was 2,000,000. Results: 256
cases reached the 128-step horizon without touching the tail, 768 selected a
root/tail redex earlier, and none hit the leaf cap. Exactly 16 control tuples
passed all four tests for their tuple, and all have `a=c=SSS`, where
`SSS=(S S) S`; `b,d` independently range over all four controls. This is a
bounded synthesis result, not a uniqueness theorem outside this grammar or
the tested horizon.

The shared continuation `SSS` gives an exact positive recurrence. For
arbitrary controls `b,c,d`, let `step=S(S SSS b)`, `zero=S c d`,
`p_k=T_k step zero`, and
`A_k=SSS p_k (b p_k) (zero p_k)`. Lean proves that for every `k` and every
existing suffix `g`,

```text
A_(k+1) g ->LO* A_k [b p_(k+1), (S p_(k+1))(b p_(k+1)), zero p_(k+1)] g
```

The proof constructs a six-contraction path: expand the `SSS` continuation,
dispatch the predecessor tower under the generated arguments, then push the
same `SSS` continuation again. Induction proves that every positive tower
reaches `A_0` and accumulates the history suffix in order. The Lean audits
report `propext`, `Classical.choice`, and `Quot.sound` for the dispatch and
descent theorems; no `sorryAx` or `trustCompiler` is used.

The pinned Rust regression checks 1,280 single-decrement cases and 1,280
complete descents from levels 0–4, with all 64 tested `(b,c,d)` choices and
old suffix lengths 0–3. It matches the exact residual syntax after six steps
per decrement. This is a positive countdown with monotonically accumulated
arguments. The exact zero-boundary transition is proved below, but its output
has not been shown to enter a reusable control state. No increment, backward
program edge, second-register invariant, halting observation, or Minsky
simulation follows from the positive countdown alone.

## Zero-boundary transition under the archive (2026-12-02)

For `p_0=T_0 s z`, the active `SSS` continuation first expands in two LO
contractions. This appends the three terms
`J=[b p_0, (S p_0)(b p_0), z p_0]`. The zero iterator then takes five
contractions, and its selected continuation takes one more while preserving
`J` and every pre-existing suffix `G`:

```text
A_0 G  ->LO*  (c q)(d q)(s z q) (J ++ G),
q = s (B s) z.
```

Lean proves the quantified result as `sss_zero_boundary_transition_lo`, using
`tower_zero_iterator_suffix_lo` and
`tower_zero_s_control_push_suffix_lo`. The pinned Rust evaluator matches the
exact eight-step path for all 64 tested `(b,c,d)` triples and suffix lengths
0–3 (256 cases). This resolves the exact zero-boundary transition with
arbitrary archived arguments. The result has a different continuation shape
from the positive decrement; it does not yet show a reusable decoded state,
and does not supply increment, backward control flow, a second register, or a
halting observation. The two zero-boundary suffix theorems audit to
`propext` and `Quot.sound`; the positive decrement/descent theorems also use
`Classical.choice`. No `sorryAx` or `trustCompiler` occurs.

### Direct state re-entry probe

The Rust harness then followed the zero residual for 32 additional LO steps
for each of the 16 activation survivors (`a=c=SSS`, four choices each for
`b,d`). All 512 transitions reached the horizon; none normalized or hit the
leaf cap. At every point it compared the exact term, with the same generated
three-term archive, against the active-state family for counter levels 0–8
and all 64 triples of controls from the four-tree grammar. There were zero
exact state matches. This rejects only direct return to that bounded family
within this horizon; it is neither a proof against later recurrence nor a
general impossibility result.

### Zero-boundary re-arming of the SSS control

The bounded search checked equality with the tower-parameterized active
family. A separate symbolic observation gives a different route: when the
zero control is also `SSS`, the iterator payload `q=step (B step) zero`
unfolds in two LO contractions to
`SSS zero (b zero) ((B step) zero)`. After the zero-boundary residual's
`SSS` continuation expands in two contractions, this payload unfold returns
the same `SSS` control skeleton with payload `zero`:

```text
sssControlState(p,b,z) := SSS p (b p) (z p)

appArgs(A_0,G) ->LO^12
  appArgs(sssControlState(zero,b,B step),
    [d q, (S q)(d q), (step zero)q] ++ J ++ G),
q = step (B step) zero,
J = [b p_0, (S p_0)(b p_0), zero p_0].
```

Lean proves the suffix-preserving trace as `sss_zero_rearm_lo`, depending on
`propext` and `Quot.sound`. Rust matches all 64 combinations of the four
small `b,d` controls and suffix lengths 0–3 after exactly 12 LO contractions.
This re-arms the syntactic control skeleton, but does not establish that the
new payload `zero` represents an integer counter, that `B step` is a useful
zero continuation, or that repeated cycles implement an increment or machine
instruction. The next A03 test is to compose this re-armed state with the
positive countdown and determine whether its changed payload/control pair
admits a reusable counter interpretation while preserving the expanded
archive.

### Exact re-entry obstruction for the tower-counter family (2026-12-02)

After re-arm, one further three-step zero-cycle has core state
`SSS (b q) (d (b q)) ((S q) (b q))`, where `q = S SSS d`. For every
`k,b,d,c,e`, this core is not `sssPositiveActiveState k d c e`: after
injecting the common outer applications, the final branch on the cycle side
has two S-spine arguments, while the positive tower-counter state has three.
Lean proves `sss_zero_cycle_state_ne_positive_active` with axiom audit
`propext` only. Companion payload lemmas show the immediate re-arm payload
has spine arity two, and the next payload `b q` cannot equal a tower-counter
payload when `b` has at most two spine arguments. Their audits are
`propext, Quot.sound` and `propext, Classical.choice, Quot.sound`; none use
`sorryAx`.

This rules out direct re-entry into this exact SSS/tower-countdown family
after the tested zero-cycle macro. It does not rule out another state decoder,
an adapter around the branch, or later orbit re-entry. The separated-seed
generalization attempt exposed the obstruction: the positive SSS dispatch
feeds the tower seed into the next branch slot, so that proof cannot make the
branch and seed independent. That failed proof was removed; it is not a
verified theorem. Park this exact re-entry route and continue B02 at the
independent archive-aware zero-endpoint question.

### Reproduction commands

The local Nix/Lean check printed the theorem-specific audits stated above:

```sh
nix develop -c bash -c 'cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures && lake env lean /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/A01Selector.lean'
```

The focused Rust regression and bounded search were run with the pinned search
shell and lockfile:

```sh
nix develop .#search -c cargo test --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_garbage_activation
nix develop .#search -c cargo run --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_garbage_activation
```

The regression passed. The run reported 1,280 decrement, 1,280 full-descent,
256 zero-boundary, and 64 zero-rearm cases; the post-boundary direct tower
family probe ran 512 LO transitions with zero exact matches, normal forms, or
leaf-cap events. The
search library emitted two pre-existing warnings (`n` unused and
`frontier_side` dead code). The manuscript was built in `.#paper` with
`pdflatex -halt-on-error -interaction=nonstopmode`; it produced a visually
reviewed three-page PDF with no overfull/underfull or undefined-reference
warnings. The PDF is a local `/tmp` build artifact; the reproducible source is
`paper/b02-tower-iterator.tex`.

```sh
nix develop .#paper -c pdflatex -halt-on-error -interaction=nonstopmode -output-directory=/tmp/pdfs/lemora problems/wolfram-s-combinator/paper/b02-tower-iterator.tex
```

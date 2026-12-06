# Pure S universality pivot — 2026-12-01

## Frontier audit and scope

The stored 14-leaf frontier has 183 residual *inputs with computational
witnesses*. All 183 now have distinct, locally Lean-verified protection
theorems, recorded in the crosswalk audit and checkpoint commit `412a25f`.
This closes the finite classification milestone; it is not a universality
result. This pivot does not continue any leaf-count enumeration: no Frontier
15 or other fixed-leaf brute-force sweep.

The certificate ledger divides the 183 by the method that recognized or lifted
them, not by computational role: 83 prior-certificate contextual cases, 13
compositional lifts, 2 tower cases, 3 compact-development cases, 24 generic24,
19 macro19, 15 suffix15, 7 typed7, 7 operand7, 5 prefix5, and 5 final5. The
shared-117 `f14BacklogMachine16` and `f14Operand66` entries reuse the same
19-state observation table; `f14BacklogMachine8` is a different 12-state
observer. These finite tables certify safety properties of marked residuals.
They are not small-state executions of S programs and do not demonstrate
Boolean gates or conditional selectors. The separate Zachos construction
below gives a counter-like recurrence and an oscillator, not an instruction
set.

The operational inventory found so far is therefore deliberately narrow:

| Proposed role | Evidence in the repo | What it establishes |
|---|---|---|
| Duplicator | The defining rule `S x y z -> x z (y z)` and existing duplication lemmas | Arguments can be copied; duplication alone is not control flow. |
| Unary countdown/reset with retained history | Zachos towers `T_0=A`, `T_(n+1)=B T_n`, with `A=S B B`, `B=S S` | A deterministic countdown whose steps add frozen `S r _` frames, followed by a reset to the successor tower. |
| Oscillator / repeated cycle | Zachos checkpoint recurrence | The seed has an infinite deterministic orbit. This is one recurrent orbit, not an instruction set. |
| Unbounded spine/frame growth | Each countdown installs one wrapper; checkpoints grow the right tower | Persistent growth on this orbit. No universal lower/upper growth theorem is inferred. |
| Zero/nonzero branch signal | `ztower_zero_succ_outputs_ne` distinguishes the zero reset output from a positive countdown output by leaf count | The one-step residual shapes differ for every `k,l`; this is an observable signal, not yet a dispatcher to two continuations. |
| Conditional selector / gate | None identified in the 14-leaf certificate families | This is the central missing primitive for a universal construction. |

## Concrete local result

`ztower_counter_macro` in `Foundation.lean` proves, by induction on `k`,

`T_k T_l ->* F_(T_l)^k (T_(l+1) T_(l+1))`, where `F_r(u)=S r u`.

An isolated Lean check of the exact macro theorem and its defining relations
compiled successfully; `#print axioms` reports no dependencies. On the full
`Foundation.lean`, Lean also reached that declaration and printed the same
axiom result, but the whole-file command was interrupted while processing the
file's many existing axiom audits, so whole-file compilation is not claimed.
The bounded Rust simulation in `search/examples/zachos_counter.rs` uses the
repo's left-outermost reducer and prints each term's leaf count, redex count,
redex address, frozen frame indices, and active pair. For 12 contractions it
observed exactly one redex at every row; the pair counts down to `(0,l)`, resets
to `(l+1,l+1)`, then adds a frame. This validates the operational reading for
the sampled trace, not universality or a general proof of unique reduction.

The first Minsky zero-test probe now has a formal branch signal. For a fixed
right counter `T_l`, the zero branch contracts to
`T_(l+1) T_(l+1)`, while the positive branch from `T_(k+1) T_l` contracts to
`S T_l (T_k T_l)`. Lean proves these terms unequal for all `k,l` by their
leaf counts in `ztower_zero_succ_outputs_ne`; an isolated local compile and
`#print axioms` audit report `[propext, Quot.sound]`. The Rust
`probe_zero_vs_positive(2)` run used the left-outermost reducer and observed
distinct 22-leaf and 24-leaf outputs after one unique contraction. This is a
branch *signal* only: it does not route either result to a chosen continuation
and does not establish a Minsky instruction.

## Three architecture hypotheses, ranked

1. **Two-counter Minsky machine over tower counters and an archive spine.**
   Encode each register as a tower index; use the existing decrement/reset
   recurrence and retain spent control/data in frozen frames. This is the
   strongest starting point because the counter-like transition is already
   exact. The missing theorem is a *zero/nonzero dispatcher* that routes a
   common program context into distinct continuations, while preserving the
   unused register and ensuring archived frames never become active redexes.
   First falsification test: search small pure-S selectors for inputs `T_0`
   and `T_1` whose next head configurations choose distinct continuations,
   with all off-path descendants checked for accidental activation.

2. **Cyclic tag system with a garbage/archive spine.** Represent the queue as
   a spine of tagged terms; consume the head tag into an inert frame and append
   the selected word at the active end. S's copying may implement append while
   the frozen contexts retain consumed symbols. The missing pieces are a tag
   discriminator, conditional append/no-append, and a proof that the active
   end advances synchronously without exposing archived redexes. Test a single
   two-symbol tag cycle before attempting a universal tag system.

3. **Rule 110 on encoded cells.** Encode the three-neighbourhood in a finite
   tree shape and seek a pure-S local rewrite whose repeated sweep writes the
   next row while preserving a dual-rail boundary. The certificate automata
   are only observers and cannot serve as the cell-update gate. The missing
   result is a verified local Boolean/ternary gate plus a clock/sweep mechanism
   that prevents asynchronous S reductions from mixing rows. Falsify early by
   checking all eight neighbourhoods and requiring the same output regardless
   of reductions inside encoded cells.

The Minsky route is the primary next experiment. A finite-state quotient of
`S` would only be useful if its induced operation table contains the required
gate *and* a representation theorem shows that quotient transitions can be
realized by term contexts. Neither condition has been shown.

## Structural invariant track

The existing exact local invariant is `root_leaf_delta`: a root contraction
changes leaf count by `leaves(z)-1`, which is nonnegative and can be zero.
At equal leaf count, total leaf depth strictly decreases, as proved by
`equal_size_depth_decreases`. Thus pure S steps are nondecreasing in leaf
count, not strictly increasing. This does not rule out universality;
garbage-based machines may grow monotonically. A useful next counterexample search is to
look for two distinct control encodings with identical bounded head/spine
observations but different required next instructions. If every proposed
selector collapses under that observational equivalence, formalize the
resulting obstruction for that encoding only; do not generalize it to all
pure-S terms without a completeness theorem.

## Next concrete step

This was the next step before the owner-requested pause. A bounded synthesis
has since found a preliminary one-leaf discriminator candidate `D = S`:
`S T_0 K0 K1` and `S T_1 K0 K1` reach head forms headed by `K0` and `K1`,
respectively. The search stopped at its first hit, with a 128-head-step and
16,384-leaf cap; it does not establish the result for `T_n` when `n > 1` or
preservation of the other counter. See the exact bounded reproducer in
`search/examples/tower_dispatch.rs`.

The earlier Frontier14 pause was fulfilled and superseded by the replacement
universality goal. A01 is now locally kernel-verified; A02 is ACTIVE.
See RESEARCH_PORTFOLIO.md and RESEARCH_CAMPAIGN_LEDGER.md for execution.
The ordered work program, including this discriminator's proof obligations,
Minsky composition, cyclic-tag and Rule 110 alternatives, finite algebra, and
structural obstruction work, is in `UNIVERSALITY_WORK_PROGRAM.md`.
Frontier 15 and all further exhaustive leaf-count sweeps remain stopped.

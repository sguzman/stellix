# Pure-S universality: future work program

**Historical planning snapshot.** The owner resumed research on 2026-12-01. The expanded, authoritative scheduling and evidence contract is now `RESEARCH_PORTFOLIO.md` and `RESEARCH_CAMPAIGN_LEDGER.md`; its A01 contains an explicit schematic derivation of the selector, and the publication lane P14 tracks the standalone manuscript. The stop recorded below describes the earlier checkpoint, not the current authorization. No Frontier15 enumeration is authorized.

Status: planning checkpoint, updated 2026-12-02. Frontier14 is complete at 183/183.
The former stop after Frontier14 was fulfilled and superseded by the owner's
replacement universality goal. Research is ACTIVE; A03 is the current package.

## Current evidence and limits

- Frontier14's 183 distinct residual protection theorems are locally verified
  and recorded in `kernel-batches/local-shards/FRONTIER14_INPUT_CROSSWALK_AUDIT.json`.
  This is a safety classification, not a universality proof.
- The Zachos tower recurrence has a Lean-checked counter-like countdown/reset
  macro and a persistent frame. Its encoding is not yet a register machine.
- The active A03 `SSS` candidate now has a Lean-verified positive countdown
  with arbitrary suffix preservation and a quantified zero-boundary residual
  under the full archive. With zero control `SSS`, Lean also proves a 12-step
  re-arm to the same syntactic control skeleton with a changed payload and
  zero control. Rust matches 1,280 decrement, 1,280 full-descent, 256
  zero-boundary, and 64 re-arm traces. Counter semantics and an increment or
  backward edge remain open; see the current A03 entry in
  `RESEARCH_CAMPAIGN_LEDGER.md` for exact claims and command evidence.
- The zero and positive one-step tower cases have different residual shapes;
  `ztower_zero_succ_outputs_ne` proves inequality by leaf count.
- The one-leaf candidate `D = S` is now formalized for the complete tower
  family in `A01Selector.lean`: inert-hole head paths are exactly six steps
  for `T_0` and three for every `T_(k+1)`, with the residual terms and hole
  multiplicities proved. The relation is preserved by arbitrary term
  substitution, but the head-marker interpretation assumes the holes remain
  inert through the displayed trace. Rust independently prints exact traces
  for `n=0..8` through `tower_dispatch`. This is a zero/nonzero branch signal,
  not yet a two-register instruction or universality result: the branches
  return different argument structures and active arguments can reduce.
- No Frontier15 or later leaf-count enumeration is planned.

## Work packages, ordered by dependency

### 1. Certify the `D = S` discriminator

**Question.** Does `S T_n K0 K1` select `K0` exactly when `n = 0`, and select
`K1` for every `n > 0`, in a stable head-normal form that leaves the other
continuation and data available as garbage?

**Work.** Save exact head traces and residual terms for the zero and positive
cases. Derive the positive case for arbitrary predecessor `T_k`, not just
`T_1`. Count occurrences of both continuation holes and show the selected
head cannot be changed by reductions confined to its arguments. Formalize the
step sequences with the existing `Template`, `HeadStep`, and `HeadSteps`
relations in `Foundation.lean`.

**Exit evidence.** A general Lean theorem for both branches, an axiom audit,
and a Rust trace with explicit redex addresses and residual trees. If the
general positive case fails, preserve the smallest counterexample and revise
the architecture.

### 2. Make a one-instruction Minsky dispatcher

**Question.** Can the selected continuation update a counter while preserving
the other counter and the archived frames?

**Work.** Define a configuration with program label, two tower counters, and
an explicit garbage/archive spine. Specify a single conditional-decrement
instruction and an increment instruction. Keep branch continuations distinct
and track all duplicated state arguments. Test the exact end-to-end transition
for zero, one, and larger counter values, including reductions inside every
copied argument.

**Exit evidence.** A Lean macro-step simulation theorem with exact premises
and conclusions, plus a finite Rust trace for both branches and a preservation
invariant for the unused register. Do not infer a machine from a head-shape
distinction alone.

### 3. Build and falsify a small two-counter machine

**Question.** Do the instruction macros compose without activating old
garbage or confusing the program counter?

**Work.** Start with a tiny machine that uses both branches, returns to a
previous instruction, and exercises each register. Prove composition of
instruction simulations and identify a halting observation that remains
visible despite monotone growth. Search for counterexamples under alternate
reduction orders and reductions in duplicated subterms.

**Exit evidence.** An inductive whole-machine simulation theorem and matching
step traces. A candidate universal basis still needs an effective translation
from arbitrary two-counter programs and a proof that halting is preserved and
reflected.

### 4. Continue bounded selector synthesis

**Question.** What other small closed S terms expose useful choices, and which
apparent choices collapse once continuations and garbage are included?

**Work.** Extend `search/examples/tower_dispatch.rs` to record each candidate's
head trace, residual, variable multiplicities, and whether a resource bound
was reached. Search contexts for multiple counter values and a shared second
register. Keep `Budget` distinct from a negative result. Cache results by
candidate, input encoding, reducer semantics, and all limits. Use structural
deduplication or a proved quotient only when it preserves the head behavior
being tested.

**Exit evidence.** Reproducible candidate table with exact bounds, positive
witnesses, and smallest counterexamples. A bounded absence result must state
its search space and cannot be promoted to a global impossibility theorem.

### 5. Test the cyclic-tag-system route

**Question.** Can the archive spine hold a queue while an active end consumes
one tag and appends the tag's word?

**Work.** Specify two tags and a short cyclic schedule. First synthesize a
tag discriminator, then test append/no-append and queue rotation separately.
Check that consumed symbols become inert and that asynchronous reductions do
not mix queue generations.

**Exit evidence.** Exact one-cycle transition theorem and a Lean invariant for
the active end and archived prefix. If the `D = S` tower selector succeeds,
compare its control costs with this route before scaling.

### 6. Test a Rule 110 local-gate route

**Question.** Can a pure-S context compute a synchronous local update on an
encoded three-cell neighborhood?

**Work.** Define the eight neighborhood inputs and output encodings. Search a
single-cell gate first; then test dual-rail encoding, boundary markers, and a
clocked sweep. Require independent of reduction order inside encoded cells.

**Exit evidence.** Eight exact gate simulations and a row-sweep invariant.
Do not treat finite observation tables from Frontier14 as executable gates.

### 7. Explore finite S-algebra quotients with realizability proofs

**Question.** Does a small finite quotient of the S-term algebra expose a
useful gate or branch relation?

**Work.** Search finite operation tables satisfying the S identity induced by
`S x y z = x z (y z)`. For any promising table, prove the quotient map from
terms and separately construct pure-S contexts realizing its transitions.
Audit whether the quotient forgets distinctions required by continuations.

**Exit evidence.** Exact table, machine-checked homomorphism, and a
representation theorem connecting quotient behavior to actual term
reduction. A table without realizability is only an abstract observer.

### 8. Develop structural obstruction results in parallel

**Question.** Which control-flow requirements are impossible for the chosen
encodings, and are there invariants broader than those encodings?

**Work.** Formalize occurrence non-erasure, nondecreasing leaf count and equal-size depth decrease, active-spine
behavior, and bounded head-observation equivalence. Search pairs of states
that collide under a proposed abstraction but require different next
instructions. Prove encoding-specific no-go results before attempting any
global theorem about pure-S computation.

**Exit evidence.** A precise invariant with hypotheses, a machine-checked
preservation lemma, and counterexample searches against nearby variants. Do
not infer normalization, periodicity, decidability, or non-universality from
finite samples.

### 9. Compare with known models and write a manuscript milestone

Once a simulation or obstruction survives formalization, check primary
literature on combinatory logic, one-combinator bases, term rewriting, and
Minsky/tag-system universality. Distinguish standard combinatory completeness
from the specific pure-S question. Record exact encodings, theorem boundaries,
novelty uncertainty, and reproducibility commands in a LaTeX draft when a
substantive theorem is ready. Do not claim novelty or universality before an
independent proof review.

## Resume order

1. Find or refute an A02 calling convention for the proved `D = S` residuals,
   preserving an unused register across zero, one, and larger counter values.
2. Attempt one two-register-preserving Minsky instruction.
3. Continue the bounded selector synthesis alongside formalization.
4. If the tower route stalls, take the cyclic-tag and Rule 110 probes in that
   order; keep finite-algebra and structural-invariant work as cross-checks.

The first three packages have direct dependencies on the current tower
construction. Later packages are alternate routes, not claims that the
Minsky path has failed. Continue under the current portfolio and ledger;
the historical Frontier14 stop no longer applies.

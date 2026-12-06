# A02 — continuation call convention, initial audit

Status: verified-restricted, 2026-12-01. A02 now has a quantified
two-continuation tower selector with strict leftmost-outermost traces and a
passive one-register outer frame. It does not establish branch isolation,
instruction composition or universality; those are A03/A04 obligations.

## Selector interface inherited from A01

For `U = a b` and `Z = b (B b) U`, the A01 head paths end in:

```text
zero:     a b Z ((b U) Z)
positive: b U ((T_k b) U)
```

Flattening the application spine gives three arguments to `a` in the zero
case, `[b, Z, (b U) Z]`, and two arguments to `b` in the positive case,
`[U, (T_k b) U]`. `A01Selector.lean` proves both signatures and arities.
Consequently a calling convention that requires one identical direct arity
for both branch continuations does not fit these residuals without an adapter.
This refutes only that narrow convention.

## Unused-register marker probe

The Lean `registerSubstitution` instantiates the two continuation holes as
`a r` and `b r`, where `r` is a third inert marker. Substitution preserves the
exact head paths. The additional quantified theorems plug an arbitrary term
`R` for `r` and prove the same paths; by the definition of `HeadStep`, the
chosen macro contracts only on the left spine and does not reduce inside the
`R` subtrees. The residuals contain 13 copies of `r` in the zero case and 6
in the positive case. Thus this placement preserves the register term
structurally across this macro, but duplicates it unequally. It does not
prove that subsequent continuation reductions leave the register value
semantically unchanged or keep archived copies inert.

## Next experiment

Specify a concrete adapter grammar whose outputs are a common configuration
shape `(label, tested-counter, other-counter, archive)`. Test the zero,
`T_1`, and `T_2` cases; require a regular or otherwise explicit decoder and
track every duplicated register/frame occurrence. First attempt a passive
archive invariant using the exact active call signatures. If the adapter
grammar cannot consume the unequal arities while preserving the decoded
register, record the smallest counterexample and revise the grammar; do not
infer that all pure-S dispatch is impossible.

## A02-1 — pre-application arity adapter and register probes

The exact selector residuals admit a useful partial arity equalization. Set
the zero continuation to `S` and the positive continuation to `B = S S`.
Write `U = S B`, `Z = B (B B) U`, `W = (B U) Z`, and
`V_k = (T_k B) U`. The additional head steps give

```text
zero:     S (Z W) (W (Z W))
positive: S V_k (U V_k)
```

Both returned configurations have head `S` and spine arity 2. `A01Selector.lean`
proves the exact substituted `HeadSteps` paths for the zero case and every
positive `k`; it proves the tower leaf formula and a leaf-count-mod-4
separation: the zero result has 61 leaves, while the positive result has
`24 + 4k`. The distinction is a decoder for these exact macro outputs; it is
not a machine instruction, and it says nothing about stability after further
reductions or about the contents of an unused register.

Rust `tower_dispatch` independently reproduces the same arity and leaf counts
for counters 0, 1, and 2. Local Lean reports no axioms for the zero adapter
trace; the positive trace uses `propext`. The leaf-count and modulo theorem
audit uses only `propext` and `Quot.sound`, with no `sorryAx` or other
nonstandard axiom.

Two direct register placements were tested. Replacing the continuations by
`S r` and `(S S) r` makes the residual head be `r`, with spine arity 3 and
17 / 14 / 14 occurrences of `r` for counters 0 / 1 / 2. Appending `r` to
`D T_n S (S S)` instead did not reach a terminal head within 128 steps; at
the cap, spine arities were 46 / 49 / 48, marker counts 3 / 4 / 5, and leaf
counts 3248 / 3085 / 3000. The latter is budget-limited evidence, not a
negative result.

A targeted continuation-pair search generated terms over `{S,r}` with exactly
one `r` per continuation and at most four leaves. Across 841 pairs and
counter inputs 0, 1, and 2, it found no result that stopped at a head `S`,
retained `r`, and had a fixed spine arity within each branch (zero separately,
positive counters 1 and 2 together). Each trace was capped at 64 head steps
and 1024 leaves. This includes the earlier stricter common-arity predicate.
It only rejects that finite grammar under these acceptance predicates; it is
not an impossibility result for other decoders or frame layouts.

### A02-2 — explicit passive-register frame

The next decoder was fixed syntactically as `S payload r`: the outer head is
`S`, the final spine argument is exactly the unused register `r`, and `r` has
no occurrences in `payload`. This keeps the field inert under head reduction
until a later instruction supplies the third argument to `S`. The same 841
continuation pairs were checked on counters 0, 1, and 2 with the existing
64-step and 1024-leaf caps. No pair produced this frame for all three inputs.
This rules out that exact passive-frame decoder within the searched grammar;
the next A02 attempt should change the frame representation, for example to a
two-rail frame, rather than simply increasing the continuation leaf cap.

### A02-3 — two-rail and reversed-field frames

The decoder was extended to an ordered two-rail frame `S (p r) (q r)`, where
both rails carry the same literal register field but may have distinct
payloads; decoding returns the exact tuple `(p, q, r)`. The equal-rail case
`p = q` was included. The search also tested the reversed single-field frame
`S r payload`. Continuations over `{S,r}` with exactly one `r` and at most
six leaves give 351 candidates and 123,201 ordered pairs. For counters 0, 1,
and 2, with 64 head steps and 1024 term leaves per trace, there were no hits
for either two-rail form, the reversed field, or branchwise-fixed spine arity.
This enlarges the previous four-leaf search by a targeted two leaves under a
new explicit frame decoder; the finite result remains inconclusive globally.

Lean also proves that the equal-rail frame `S (p r) (p r)` has no head step
for arbitrary `p` and `r`, because its outer S has only two arguments. The
theorem is axiom-free. This establishes the intended inert-frame property, but
no tested continuation pair synthesizes that frame.

The single-marker continuation subgrammar is recorded in
`dead-ends/A02-one-marker-continuations.md`. Keep the A01 theorem; the next
campaign tests alternative counter representations.

### B01 bounded multi-marker follow-up

The continuation grammar was expanded to allow any positive number of marker
occurrences per term, through five total leaves. This gives 527 continuations
and 277,729 ordered pairs. Under the same 0/1/2 inputs, 64-step and 1024-leaf
caps, the search found no branchwise-fixed-arity, asymmetric two-rail, or
left-register frame. This remains bounded evidence. The tested continuation
grammars and reopen conditions are summarized in
`dead-ends/B01-small-marker-adapters.md`.

### A02-4 — frozen outer register frame

The register need not be placed inside either branch continuation. Keep it in
an outer context `F_r(t) = S r t`, and run the selector in the right-hand body.
The outer S has only two arguments, so no head redex can consume or duplicate
the register. For every full S step `t -> u`, context closure gives
`F_r(t) -> F_r(u)` by reducing in the right child. Lean proves this lifting for
arbitrary finite `Steps`, proves the zero and all-positive adapter paths lift,
and proves that the adapter bodies contain no register marker, so the frame
contains exactly one. The generic frame-lifting theorem is axiom-free; positive
path and occurrence audits use only `propext`.

The output decoder is now an injective encoding on valid states. Define
`AdapterBranch = zero | positive k` and map its constructors to the exact Lean
terms `zeroAdapterConfig` and `positiveAdapterConfig k`. The zero payload has
61 leaves; positive payloads have `24+4k`, proving both zero/positive
separation and injectivity in `k`. Wrapping this body in `F_r` gives an
injective map from `(r, AdapterBranch)` to the framed syntax. The proof uses
the standard Lean axioms `propext` and `Quot.sound` only through the existing
leaf theorem dependencies; no `sorryAx` is used. This is a structural decoder
on the encoded image, not a full machine transition theorem.

Rust independently ran leftmost-outermost reduction on the closed frames
`S T_m (D T_n S (S S))` for `m,n = 0,1,2`. It matched the body head-path
control for all nine cases: eight steps for `n=0`, four for `n=1,2`; the outer
frame remained `S T_m body` with spine arity 2 and the exact `T_m` term in the
register field. This is the first concrete passive-register calling
convention for the selector. The Lean theorem certifies a full contextual
reduction path, while the earlier direct evaluator comparison covered only
nine closed cases. The branch payloads are exactly `zeroAdapterConfig` or
`positiveAdapterConfig k`, so the existing leaf discriminator and embedded
`T_k` formula remain available to a decoder.

The formal strategy gap is now closed for this adapter macro. `LOStep` gives
root redexes priority, descends left before right, and permits right descent
only when the left subtree is normal. `HeadStepSafe` annotates each left-spine
step with the root-priority guard. Its substitution theorem uses the invariant
that every such source has head `S` and at least three spine arguments; a left
frame adds another argument, so substitutions cannot turn that context into a
new root redex. Lean proves both adapter traces (zero and every positive `k`)
as `LOSteps`, and lifts them through `F_r` for every `r` with a `NoRedex`
certificate. The generic frame lifting is axiom-free; the selector framed
traces report `propext` and `Quot.sound` through the current syntax/leaf proof
dependencies, with no `sorryAx`. In particular this applies to every tower
register using `tower_no_redex`.

### A02 disposition and next campaign

The exact macro and decoder are recorded. A03 now tests whether one common
continuation routes zero and positive results to a self-dispatching decrement
state; the first bounded attempt is recorded in
`A03_INSTRUCTION_SYNTHESIS.md`. Increment, program labels, instruction
composition and halting reflection remain open. Do not enlarge the closed-term
leaf census.

### A02-5 — recursive tower iterator as a candidate calling convention

The tower family has a second exact interface, formalized in
`A01Selector.lean`. For every `k`, `step`, and `seed`, strict leftmost-outermost
reduction gives

```text
T_(k+1) step seed  ->LO^2  step seed (T_k step seed)
T_0     step seed  ->LO^5  seed tail (step seed tail)
tail = step (B step) seed
```

The first equation exposes one predecessor as an argument after exactly two
contractions; the base equation has a separate continuation shape. New Lean
theorems lift both paths through `passiveRegisterFrame register body` for any
`NoRedex register`, so the outer register term is retained literally while
the body follows the trace. All four iterator theorems report only `propext`
in the axiom audit, with no `sorryAx`.

The Rust regression in `search/examples/b02_tower_iterator.rs` checks all 16
pairs of closed S trees through three leaves for the zero case and 80 pairs
across positive levels 1 through 5. Its strict-LO tree evaluator reports the
expected five and two contractions. The source note
`paper/b02-tower-iterator.tex` compiles to a one-page PDF in
`/tmp/lemora-b02-tower-iterator/`.

This is a decrement-shaped iterator interface, not yet a counter instruction:
we have not found `step` and `seed` encodings that turn `step seed predecessor`
into a decoded next machine state while preserving additional data. The zero
case also does not yet share that positive state shape. Continue A02 with a
targeted synthesis for `step`/`seed` and an explicit decoder for both branches,
tracking predecessor and archive/register occurrences. A hit must be proved as
a uniform macro; a finite no-hit result must state its grammar and caps.
Frontier14 enumeration remains closed.

### A02-6 — equal-arity tower dispatch

Take inert holes `x = hole 0` and `y = hole 1`, set `s_x = S x`, and write
`p_k = T_k s_x y` and `q = s_x (B s_x) y`. The iterator recurrence now gives
the exact selector:

```text
positive: T_(k+1) s_x y  ->LO^3  x p_k (y p_k)
zero:     T_0     s_x y  ->LO^5  y q (s_x y q)
```

Lean proves these paths as `tower_positive_s_dispatch_residual_lo` and
`tower_zero_s_dispatch_residual_lo`. The decoded heads are respectively `x`
and `y`; each head has exactly two spine arguments. Marker counts are `(3,3)`
in the positive residual and `(5,4)` in the zero residual. The positive
predecessor is duplicated, once under each continuation. The existing
`passiveRegisterFrame_lo_steps` theorem lifts either branch through an outer
`S register body` frame when the register is normal, and the specialized
positive dispatch frame is `tower_positive_s_dispatch_framed_lo`. These Lean
results use only `propext`/`Quot.sound` in the current axiom audit, with no
`sorryAx`.

For `step = seed = S`, Lean proves for every `n` that `T_n S S` reaches the
explicit `B^n`-wrapped zero residual and that this residual has no redex
anywhere. This particular tower orbit therefore has a proved strict-LO normal
form for every `n`; Rust independently checks the exact `2n+5` contraction
count for levels 0 through 8.

The targeted Rust example now has three regression tests: the arbitrary
iterator equations (16 zero and 80 positive closed-control cases), the
`step=seed=S` nested B-frame output for levels 0 through 8 with exactly
`2n+5` LO contractions, and the positive two-continuation formula for 80
closed control pairs across levels 1 through 5. All three pass locally in the
pinned search shell. The corresponding LaTeX note is
`paper/b02-tower-iterator.tex`.

This closes A02's restricted calling-convention criterion, not the machine
problem. It is a branch-head signal with equal arity and a syntactic decoder;
it does not prevent the dormant `y p` continuation from being evaluated later
under full LO, nor prove either continuation updates a machine state. A03
reopens from this architecture. First test whether an active positive
transition can keep `y p` as explicit garbage while producing one decoded
next configuration, and whether the zero continuation has the matching
control/register frame. Do not resume the rejected small-control grammar
without this new decoder and acceptance predicate.

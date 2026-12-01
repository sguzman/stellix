# A02 — continuation call convention, initial audit

Status: active, 2026-12-01. This is a first exact interface audit, not a
completed Minsky instruction.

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

### Next A02 question

Change the configuration interface so the other register is a data field of
the selected macro output rather than an extra continuation argument or a
trailing redex. Define an explicit decoder first, then search for an adapter
whose three test instances agree under that decoder and preserve the field.
Carry the exact A02-1 traces into the search as a control. If this interface
has no small solution, record the minimized counterexample and move to a
two-rail/frame representation; do not enlarge the closed-term leaf census.

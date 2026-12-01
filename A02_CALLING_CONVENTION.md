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

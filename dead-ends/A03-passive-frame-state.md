# A03 dead end: passive nested frame does not update fields

## Hypothesis and target

The injective state shell `S r (S label body)` might support a two-counter
instruction by reducing its active body while leaving an unused register and
program label available for the next dispatch. The target was an updateable
state representation under strict leftmost-outermost S reduction.

## Exact result and verification

`A01Selector.lean` defines `passiveRegisterPair` and proves:

- for normal `r` and `label`, any strict-LO step of `body` lifts through the
  nested frame (`passiveRegisterPair_lo_steps`);
- the triple-to-tree encoding is injective
  (`passiveRegisterPair_injective`);
- every single strict-LO step from the nested frame decomposes into a step of
  `body` and has output `S r (S label body')`
  (`passiveRegisterPair_lo_step_decompose`).

The decomposition and lifting theorems are axiom-free; injectivity reports
only `propext`. The exact local check was:

```sh
nix develop -c bash -c 'cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures && lake env lean /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/A01Selector.lean'
```

It exited 0 and the new declarations reported no `sorryAx`.

## Classification and scope

This is an obstruction to updating either field while each transition remains
inside the same passive nested-frame shape. The original frame remains useful
for preserving inert data during a body computation, but it is not a mutable
two-counter machine configuration by itself. This does not rule out applying
the partial frame to an additional argument, allowing the state shape to open,
or reconstructing a fresh frame after a branch.

## Revisit condition and next direction

Reopen only with an explicit term that applies or otherwise opens the passive
frame and reconstructs a decoded successor state. The next A03 attempt should
search for that active transition and formalize its branch traces. The failed
common-continuation grammar result remains separate in
`A03_INSTRUCTION_SYNTHESIS.md`; neither result implies non-universality.

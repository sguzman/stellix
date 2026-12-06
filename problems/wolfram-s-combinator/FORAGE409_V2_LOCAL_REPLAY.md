# Forage409 program-free CTS proof — local replay

## Exact source and verification

The public repository `Forage409/pure-s-combinator-universality-lean4` still
resolved to `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` when checked with
`git ls-remote` on 2026-12-03. A blob-filtered, sparse checkout of the two
imported source files and `formal_program_free/` was made under the ignored
`.workspace/forage409-source-audit/`; no source was copied into Lemora.

The complete source module `formal_program_free/program_free_cts.lean` and its
imports `phase_layout.lean` and `protected_opening.lean` compiled locally with
Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) in Lemora's
Nix `.#search` shell. Command (run from the repository root):

```sh
nix develop .#search -c bash -c '
  cd /home/sguzman/Code/Math/lemora/.workspace/forage409-source-audit
  export PATH=/home/sguzman/Code/Math/lemora/.workspace/elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH
  export LEAN_PATH=.:formal_program_free
  lean -o protected_opening.olean protected_opening.lean
  lean -o phase_layout.olean phase_layout.lean
  LEAN_PATH=.:formal_program_free lean formal_program_free/program_free_cts.lean
'
```

Exit status was 0. The source's `#print axioms` output reports:

- `FormalProgramFree.pfSelect_step_sound`: `[propext]`;
- `FormalProgramFree.cts_step_simulated_by_pfTrace`:
  `[propext, Quot.sound]`;
- `FormalProgramFree.program_free_cts_halting_iff` and its automaton variant:
  `[propext, Quot.sound]`.

No `sorryAx`, `trustCompiler`, or `Classical.choice` appeared in the build log.
The full log remains at the ignored path
`.workspace/forage409-source-audit/BUILD_2026-12-03.log` (SHA-256
`9bec8a305ee331ed3872a867c14a243acabd160c6707fa7f6795cb1f8a4d064c`).

Source SHA-256 at the pinned commit:

| File | SHA-256 |
|---|---|
| `protected_opening.lean` | `ef45c93e7db1c359f0d0e4daafe5f6324211a74fcedc39960635d39508917153` |
| `phase_layout.lean` | `6839cbabdd21091e90e42ab596d574b02787f8c05d0d73dd534af6d04d01aee9` |
| `formal_program_free/program_free_cts.lean` | `01b6b9affc52991f67253001a1cbd846de1075513d02268bf168ee8498cd9ad4` |

This is a kernel replay of the pinned source module, not an independent
reconstruction of the proof or a review of every mathematical design choice.

## What the formalized result says

`program_free_cts_halting_iff` states, for every finite cyclic-tag program `P`
and input word `w`,

```text
CTSEventuallyHalts P w
  ↔ ∃ k reached, PFTrace k (encodeProgramFreeCTS P w) reached
                    ∧ pfRootHalt reached = true.
```

`PFTrace` iterates the one fixed function `pfSelect : Term → PFOutcome`.
`pfSelect_step_sound` proves that every reported `.step` is one valid
contextual S contraction. `cts_step_simulated_by_pfTrace` and its run-level
composition establish the CTS simulation. Since cyclic tag systems are a
universal model, this is a credible constructive universality candidate under
the selected-path/controller interpretation.

## Architecture boundary, corrected attribution

The Forage409 v2 source does **not** use the `L_i(X) → S X (v_i X)` live-cell
macro quoted in the forum exchange. That macro is described by
Alexander/cinematicstrawberry for the distinct construction in their own
`[27]`; do not attribute it to Forage409.

In the Forage409 source, the term stores a phase ring, queue cells, status
records, and per-phase appendant templates as version-coded trees. The fixed
selector performs these steps on every invocation:

1. `pfReadState` traverses and parses the bare term using `scanPhases` and
   `scanQueue`.
2. `pfDecideAction` inspects the decoded phase/cell statuses and decides
   whether to mark a bit, stage/copy an appendant bit, hand off the phase, or
   open a fresh tail slot.
3. `pfSelectAddress` chooses the path for the required version write or
   opening, then `pfSelect` contracts at that address.

The local write/opening operation is implemented by native S reductions;
`good_phase_opening_trace` proves a selected unopened generator opens in six
or seven contractions. But the state scan and high-level choice of which field
to update are performed by the external selector. “Program-free” means
`pfSelect` takes only the bare term and no explicit `P` or `w` parameter; the
program and input are encoded in that term. It does not mean the selector is
the fixed leftmost-outermost strategy.

This is materially different from Lemora B04's current fixed-LO interface:
`Cell(tag, tail) = S tag tail`, with the fixed A02 `T0/T1` macros consuming
the active head and carrying generated terms as an argument suffix. The B04
screens sought a pure-S tail handler under that fixed LO path; they did not
test a data-aware selected-address scheduler or Forage's version-record
encoding.

## Interpretation and stop point

Wolfram's challenge announcement explicitly allows a weaker notion in which
some evaluation path performs a deterministic computation, but also warns
that encoder, detector, and decoder should not themselves supply universal
computation. The Forage source gives a full formal theorem for a fixed
term-aware selected-path controller and sound S contractions. The same
repository also presents a controller-separation result in which a
root-restarted controller simulates computation using the trivial
non-erasing leaf-splitting rule. That is evidence that the controller class
alone does not isolate the computational contribution of the S rewrite rule.

The pinned Lean proof is now locally kernel-checked. Whether this
construction satisfies the sponsor's auxiliary-computation caveat is a scope
judgment, and no committee acceptance or rejection is public evidence here.
This is a credible complete-solution candidate under one stated interpretation,
not a confirmed resolution or prize result. Per the research checkpoint, stop
for owner review before making any public solution claim or submission.

The public repository lists `WOLFRAM_S_PRIZE_SUBMISSION.pdf` as the 82-page
paper artifact. It was not downloaded or visually reviewed in this replay; the
verified evidence here is the Lean source build, not a typeset-paper review.

Sources: pinned source URLs at commit `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`
include [`program_free_cts.lean`](https://github.com/Forage409/pure-s-combinator-universality-lean4/blob/fd31dfb0f018e41fef08f6d5ddef6344a10d29b1/formal_program_free/program_free_cts.lean), [`phase_layout.lean`](https://github.com/Forage409/pure-s-combinator-universality-lean4/blob/fd31dfb0f018e41fef08f6d5ddef6344a10d29b1/phase_layout.lean), and [`protected_opening.lean`](https://github.com/Forage409/pure-s-combinator-universality-lean4/blob/fd31dfb0f018e41fef08f6d5ddef6344a10d29b1/protected_opening.lean); the v2 report is in the
[Wolfram Community thread](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682).
The sponsor's path and auxiliary-computation language is in the
[official announcement](https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/).

# Negative lane

## 2026-12-06 UTC — bootstrap and N-B09-01 start

- Scope: N-B09-01 only — an exact regular-event reachability result on a precise nontrivial infinite domain beyond existing classes, or a concrete abstraction failure. No B06 recurrence or larger frontier census.
- Worktree: `/home/sguzman/Code/Math/wolfram-s/stellix-negative`; branch `agent/negative`.
- Baseline: `8afe2b73e8777bc67ab1fc1080b0139d8b639944`. The checked-out `main` and new lane branch are one commit behind cached `origin/main` (`41df0a90b789d6eb1b849192a47f3ebc37f9c6ce`); bootstrap used the local baseline without fetching.
- Migration receipt present: source `c2c1347a4e48f2b2ec927b996bb862bfc9762360`, imported subtree `b7b99384fb1f586b6c623eb526b2bbd6134540d1`, 318 tracked files.
- Reused `/home/sguzman/Code/Math/lemora/.workspace`; no cache download or network fetch. `bash scripts/agent-bootstrap.sh negative` passed.
- Lean smoke: `lemora_mathlib_smoke` compiled; `#print axioms` reported `[propext]` only. No forbidden axioms appeared.
- Rust smoke: pinned Nix `.#search` release library tests passed: 114 passed, 0 failed, 12 ignored. One pre-existing unused-variable warning in `src/symbolic.rs:1779`.
- Nix pin: `flake.lock` resolves `NixOS/nixpkgs` to `0dc498bfe49baeb18b0f9891e800b53bb2603193`; the Rust command used `nix develop .#search` and the repository's locked Cargo dependencies.
- Bootstrap verifies only the local environment; inherited proofs have not been replayed here.

### Bootstrap revalidation — 2026-12-06 UTC

- Re-ran `bash scripts/agent-bootstrap.sh negative` from commit `bcbc0214c905df358960edd762554eb694927bbd` on branch `agent/negative`. It reused `/home/sguzman/Code/Math/lemora/.workspace`; no cache download or network fetch occurred. The cached `origin/main` remains `41df0a90b789d6eb1b849192a47f3ebc37f9c6ce` and was not refreshed.
- Lean/Mathlib smoke passed; `lemora_mathlib_smoke` reports `[propext]` only, with no forbidden axiom matches. Pinned `nix develop .#search` release library tests passed: 114 passed, 0 failed, 12 ignored. The existing unused-variable warning at `src/symbolic.rs:1779` remains.
- The local Nix and Lean commands succeeded in the available sandbox, so no escalation was needed. Local receipt: `.stellix/bootstrap/negative.receipt` (ignored).

### N-B09-01 initial lead

- Read the assigned overlap sources: `REGULAR_SEPARATORS.md`, `BOUNDED_SLICES.md`, `ZACHOS_EVENTS.md`, `ZACHOS_CONFIGURATIONS.md`, `COMPOSITIONAL_DOMAINS.md`, `PROTECTED_SKELETONS.md`, `SYMBOLIC_CERTIFICATION.md`, plus the portfolio and campaign ledger.
- Prior-art/overlap matrix, proposed invariant, and exact finite-algebra formulas are recorded in [B09_THREE_PHASE_SKELETON.md](../../problems/wolfram-s-combinator/B09_THREE_PHASE_SKELETON.md).
- Lead: adjoin a protected three-phase skeleton to the existing regular compositional domain. Its proposed finite summary is exact by phase decomposition and yields a regular event decision procedure on the enlarged class, assuming the inherited exact D summary theorem.
- The B09-owned Lean module now proves phase-step classification, D3 forward closure assuming D one-step closure, realizability of independent slot descendants, and exact future-state formulas for P, R1, and R2. `bash scripts/check-lean.sh B09ThreePhase` passed against the locally rebuilt Foundation.olean. Exact axiom outputs contain only permitted `propext`, `Classical.choice`, and `Quot.sound`; no forbidden axiom was reported.
- The offline B09 Rust example passed 51,072 complete formula-versus-reachability comparisons on selected deterministic algebras with normal D components. Bounded eight-round checks covered 955 concrete states from nonnormalizing Zachos slots in all three phases; this is regression evidence only.
- The strict extension is D plus the new root family P(D); the R1/R2 phase outputs parse inside the inherited D grammar. No B06 source or shared Rust library was changed. No novelty claim. Next: compare D's inherited summary and the B09 explicit images on additional nonnormalizing components, then investigate broader protected skeleton families or a genuine abstraction obstruction.

### N-B09 recursive protected chain — 2026-12-06 UTC

- Generalized the extra two-slot skeleton to `Y_0(d)=S d`, `Y_(n+1)(d)=S S Y_n(d)`, `P_n(d,w)=S S Y_n(d) w`. For every `n≥0`, the next root step is `P_(n+1)(d,w) → S w (P_n(d,w))`. The base `P_0` is the inherited guarded one-phase D case.
- `B09ThreePhase.lean` now proves arbitrary-step classification for all finite `n`, exact pre/post phase splitting (`b09_chain_p_future_formula`), the finite subset recurrence (`b09_chain_p_recursive_summary`), and forward closure of `B09ChainDomain` under inherited D closure plus `P_0∈D`. The underapplied wrapper has its own all-term independent-slot theorem and exact finite summary. The extended grammar consists of old D3, `P_n` for `n≥1`, and wrappers `S w t` for `w∈D` and `t` in the extended domain; it is regular when D is regular. Lean proves the phase-chain spine and excludes its roots from old P/R1/R2 shapes; the inherited D grammar guards exclude them from D.
- Fresh `bash scripts/check-lean.sh B09ThreePhase` passed after the chain proof. The chain, finite-summary, and closure declarations audit only to permitted `propext`, `Quot.sound`, and inherited `Classical.choice`; no `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` was reported.
- Offline targeted Rust replay passed with the command `nix develop .#search -c cargo run --offline --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b09_three_phase`: 51,072 original three-phase complete comparisons, 4,032 two-slot comparisons, and 32,256 recursive-chain complete comparisons (depths 0–7, 28 deterministic algebras, 12 normal D components). Chain comparisons also checked singleton-event acceptance directly. Bounded eight-round inclusion covered 955 original-phase, 1,215 two-slot, and 11,044 chain states from nonnormalizing Zachos slots; the chain probe used an 800-leaf cap. These are bounded regression checks; completeness comes from the Lean identities relative to the inherited D summary.
- No shared Rust library or B06 files changed. Dossier: [B09_THREE_PHASE_SKELETON.md](../../problems/wolfram-s-combinator/B09_THREE_PHASE_SKELETON.md). Next: independently cross-check the recursive summary on more nonnormalizing D compositions and complete the finite-state table construction argument for regular safe-language recognition.

### N-B09 exact grammar recognizer replay — 2026-12-06 UTC

- Added an executable grammar-directed recognizer/evaluator for inherited D terms, old protected roots, arbitrary finite chain roots, and wrappers `S w t`. Event decisions are computed by intersecting the exact summary with the detector's accepting states. The implementation uses the inherited D solver on guarded slots and explicit B09 transformers on extension roots; it is a cross-check of dispatch and summary behavior, not a literal bottom-up table machine.
- The first replay found an implementation mistake in the wrapper evaluator: it omitted the leading `S` state when composing the wrapper's three leaves. Correcting the finite-algebra combination made all checks pass; the underlying Lean wrapper formula was unchanged.
- Offline targeted replay passed: 64,680 recognizer/event-decision comparisons against complete concrete closures; prior complete comparisons remain 51,072 three-phase, 4,032 two-slot, and 32,256 recursive-chain. Additional bounded probes used three further nonnormalizing D compositions and covered 4,845 chain states at six rounds, alongside the existing eight-round Zachos probes (955 three-phase, 1,215 two-slot, 11,044 chain); bounded inclusion is regression evidence only.
- Nix was initially unable to reach its daemon socket in the sandbox. The user-requested local execution was approved through the escalation prompt, after which the offline check and run succeeded. No network fetch was required beyond Nix identifying the local worktree input.
- Dossier now records what the executable recognizer establishes and the distinction from the finite table regularity argument. Next: implement the finite table update as a literal bottom-up recognizer and compare its output against this grammar-directed evaluator.
- Added an executable finite table indexed by every pair of subsets of each tested Q. Its base row uses the inherited `P_0` formula and each subsequent row applies the Lean recurrence. All 32,256 chain slot/depth lookups at depths 0–7 and `|Q|≤5` agree with the recursive formula and complete closures. This is a finite-table recurrence replay; the next step remains composing it over arbitrary input tree syntax with inherited D-state dispatch.

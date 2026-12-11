# B09 lead: a three phase protected skeleton

Status: exact phase and future-state identities are Lean-checked in
`B09ThreePhase.lean`; targeted Rust evidence is in
`search/examples/b09_three_phase.rs`. A recursive protected-chain extension
now allows arbitrarily many finite head-activation phases. The inherited D
summary algorithm and its regular-automaton construction retain the limits
recorded in their source notes. This remains a restricted exact result, not a
general reachability theorem.

## Prior-art and overlap matrix

| Existing result | Exact overlap | Gap this lead targets |
|---|---|---|
| `ZACHOS_EVENTS.md` and `ZACHOS_CONFIGURATIONS.md` | A finite-state macro algorithm for the unique tower orbit and its regular wrapped configurations. | A new nontrivial finite head interaction around an arbitrary member of the existing domain. |
| `COMPOSITIONAL_DOMAINS.md` | Exact future-state sets on a regular forward-closed domain with nested guarded duplication, including one bounded two-phase activation. | The guarded activation admits only zero/one argument in the tested second component; a two-argument component can undergo one additional internal contraction. |
| `PROTECTED_SKELETONS.md` | A general sufficient criterion: finite protected symbolic descendant closure plus exact slot summaries gives exact event reachability. | Instantiate it with a distinct three-shape closure and state its explicit transformer. The general criterion itself is not claimed as new. |
| `REGULAR_SEPARATORS.md`, `BOUNDED_SLICES.md` | Generic one-step finite-algebra saturation and bounded-slice decision criteria. | This class has infinite traces and does not rely on a finite size slice; it computes exact future states directly. |

## Domain and invariant

Write application left-associatively, let `Y = (S S) S`, and let `D` be the
forward-closed regular compositional domain of `COMPOSITIONAL_DOMAINS.md`.
For `u,v,w in D`, define

```text
P(w)       = ((S S) Y) w
R1(u,v)    = (S u) (Y v)
R2(u,v,w)  = (S u) ((S v) (S w))
```

The invariant is the regular class

```text
D3 = D union {P(w)} union {R1(u,v)} union {R2(u,v,w)}.
```

For the inherited grammar of `D`, `R1(u,v)` and `R2(u,v,w)` with D slots
already belong to `D`: `Y v = S S S v` is its guarded one-phase case, and the
remaining outer S heads are underapplied. They are listed as phase forms to
state and verify the complete boundary transformer. The strict enlargement is
therefore exactly the new root family `{P(w) | w in D}`.

The only skeleton contractions are

```text
P(w)      -> R1(w,w)
R1(u,v)   -> R2(u,v,v)
```

where each arrow is the indicated head contraction. In `P`, the fixed `Y` is
`S S S`, which has two arguments and is not itself a redex. In `R1`, the only
skeleton redex is the `Y v` subterm. In `R2`, all displayed `S` heads have at
most two arguments. Other steps are confined to the `D` slots. After either
duplication, copied slots may evolve independently, and each remains in `D`.
This gives forward closure. `P(S)` is outside the listed guarded activations of
`D`: its root has three arguments, its first root argument is `S`, and its
second root argument `Y` has spine two. The one-phase activation requires the
second argument to have spine at most one; the two-phase activation requires
the first argument to be `S S`. The Zachos active-pair grammar requires a tower
as its left component, while `S S Y` is not a tower; the underapplied and
wrapper forms have root spine below three. Thus `P(S)` witnesses strict
extension by the stated D grammar.

The closure uses protected holes: every `D` slot occurs below a fixed argument
edge in all three shapes. Contractions duplicate slots only into argument
positions. This is the invariant needed to rule out redexes crossing a slot
boundary; unlike the unrestricted regular-separator abstraction, no independent
slot is ever moved into function position.

## Exact future-state transformer

Fix any finite deterministic bottom-up algebra `(Q,s,d)`, where `s` is the
state of `S`, `d(a,b)` is the state of application, and let `V(t)` be the set
of states of all contextual descendants of `t`, including `t`. The existing
exact `D` solver supplies `V(u)` for each slot. Put `g = d(d(s,s),s)`, the
state of `Y`, and define

```text
a(q)       = d(d(d(s,s),g),q)
b(q,r)     = d(d(s,q),d(g,r))
c(q,r,t)   = d(d(s,q),d(d(s,r),d(s,t)))
```

Then the exact summaries are

```text
V(P(w))       = {a(q)       | q in V(w)}
                union {b(q,r) | q,r in V(w)}
                union {c(q,r,t) | q,r,t in V(w)}

V(R1(u,v))    = {b(q,r)   | q in V(u), r in V(v)}
                union {c(q,r,t) | q in V(u), r,t in V(v)}

V(R2(u,v,w))  = {c(q,r,t) | q in V(u), r in V(v), t in V(w)}.
```

For `P`, before the first skeleton contraction there is one live copy of `w`,
giving the diagonal `a` image. After that contraction, the two copies can
descend independently, giving the `b` image for `R1`; after the `Y` contraction
the second copy is duplicated once more and its descendants can again vary
independently, giving `c`. For `R1`, the `b` states are the pre-contraction
states; its post-contraction states are exactly the `c` image. `R2` has no
skeleton contraction, so its exact set is the `c` image. Soundness follows by
classifying a finite trace by its phase and slot reductions. Completeness
follows by choosing the indicated slot descendants and executing the fixed
skeleton contractions at the phase boundary; duplicated occurrences can then
be reduced independently. In particular, the formulas respect diagonal
duplication at each contraction rather than allowing independent choices before
the copy is made.

The Lean module proves exact descendant-state identities for all three
constructors, including arbitrary reductions in every slot. It also proves
phase classification and realization: every concrete step remains in one of
the three forms, and every independent tuple of slot descendants is reachable.
`b09_domain_step_closed` proves closure of `D3` under the explicit hypothesis
that `D` is one-step closed.

Every summary component ranges over finite subsets of `Q`. For the D3 decision
procedure, retain the existing D summary on inputs in D; on `P(w)`, evaluate
the diagonal pre-contraction summary and the exact D summary of `R1(w,w)`.
Equivalently use the displayed union of the `a`, `b`, and `c` images. The new
root family is a fixed tree constructor over D, so its grammar product is
regular. Where the phase forms overlap D, their summary agrees because each
formula equals the exact descendant-state set. For any regular event `H` with
`F`, `t in D3` reaches `H` iff `V(t) intersect F` is nonempty. The relative
safe language `D3 intersect {t: V(t) intersect F = empty}` is therefore
regular and forward-closed. This is the proposed exact regular-event decision
result on `D3`.

## Limits and next verification

`bash scripts/check-lean.sh B09ThreePhase` compiled the module against the
locally rebuilt `Foundation.olean`. B09 axiom audits report only the permitted
`propext`, `Classical.choice`, and `Quot.sound` dependencies where present; no
`sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` appears. The proof does not
depend on B06 declarations.

The offline Rust example compared the original formulas with complete
unrestricted reachability on 51,072 finite closures, using 28 deterministic
algebras with two to five states and normal tower/underapplied components. Its
bounded eight-round prefix checks covered 955 reachable terms from
nonnormalizing Zachos slots in the original three phases. The extension adds
4,032 complete two-slot comparisons and 32,256 comparisons for recursive chain
depths 0 through 7 over 12 normal D components and the same 28 algebras. Its
bounded eight-round inclusion checks cover 1,215 two-slot and 11,044 recursive
chain states using nonnormalizing Zachos components, with an 800-leaf cap.
The recursive complete comparisons also checked event intersection for a
singleton accepting state in each algebra. Bounded checks can refute omissions
but do not prove completeness. The shared Rust library was not changed.
Existing library warnings remain unrelated. No novelty claim is made.

### Arbitrarily deep finite activation chain

For `d,w ∈ D`, define

```text
Y_0(d)       = S d
Y_(n+1)(d)   = S S Y_n(d)
P_n(d,w)     = S S Y_n(d) w
W(w,t)       = S w t
```

`P_0(d,w)` is the inherited guarded one-phase D case because its guard is
`Y_0(d)=S d`. For every `n≥0`, the exact next activation is
`P_(n+1)(d,w) → W(w,P_n(d,w))`. The recursive `Y_n` and outer slot positions
are protected: before that root step, every reduction is inside the single
`d` and `w` slots. The output wrapper is underapplied, so its only reductions
are independent reductions of its D argument `w` and its right child.

The extended domain `Dchain` is the old D3 domain together with `P_n(d,w)` for
`n≥1` and wrappers `W(w,t)` where `w∈D` and `t∈Dchain`. It is a regular tree
grammar when D is regular: the phase chain is generated by
`Y ::= S D | S S Y`, `P ::= S S Y D`, and `W ::= S D E`, with `E` also
containing the old D3 grammar. The Lean closure theorem requires only the
inherited D one-step closure and `P_0(d,w)∈D`; the latter is the guarded
one-phase production in `COMPOSITIONAL_DOMAINS.md`. In particular, the new
phase family is closed without a fixed upper bound on `n`. Each `P_n` for
`n≥1` lies outside old D: its second root argument `Y_n` has spine two, while
the guarded one-phase rule requires a spine-at-most-one argument. It is not
the old D3 root `P(w)`, whose second argument is the fixed `S S S`; the R1/R2
phase forms have a different left application shape. Thus the extension is
strict relative to D3. Lean proves `b09_chain_y_spine`,
`b09_chain_p_ne_old_P`, `b09_chain_p_ne_R1`, and `b09_chain_p_ne_R2`; exclusion
from the base D production follows from the inherited grammar's guards above.

For a finite deterministic algebra `(Q,s,δ)`, let `V(t)` be the set of states
of all contextual descendants. Define
`YState_0(q)=δ(s,q)` and
`YState_(n+1)(q)=δ(δ(s,s),YState_n(q))`. The pre-activation image is

```text
Pre_(n+1)(A,B) = {
  δ(δ(δ(s,s),YState_(n+1)(q_d)),q_w)
  | q_d∈A, q_w∈B
}.
```

Lean proves the exact recurrence

```text
V(P_(n+1)(d,w)) =
  Pre_(n+1)(V(d),V(w))
  ∪ δ[ δ(s,V(w)), V(P_n(d,w)) ].
```

The base `V(P_0)` is supplied by the inherited D summary. Each recursive
iteration performs finite set products and one finite algebra image, so the
summary is computed for any given finite chain, however large. The underapplied
wrapper summary itself is Lean-proved exact for arbitrary child terms. For a
finite Q, the chain's bottom-up automaton state can store the finite table
`T_n(A,B)` for every pair of subsets `A,B ⊆ Q`; one `S S` layer updates this
table by the displayed recurrence and updates `YState_n` by its finite state
map. Only finitely many such tables exist. The `B09ChainDomain` closure theorem
covers the old D3 cases, all chain roots and their wrapper descendants; exact
regular-event decisions follow by testing whether the resulting finite state
set intersects the detector's accepting states. The exact chain,
finite-summary and closure theorems compile with only the permitted
`propext`, `Quot.sound` (and, where inherited-domain closure is used,
`Classical.choice`) axioms; none reports `sorryAx`, `Lean.ofReduceBool`, or
`trustCompiler`.

Replay command: `bash scripts/check-lean.sh B09ThreePhase` and
`nix develop .#search -c cargo run --offline --release --manifest-path
problems/wolfram-s-combinator/search/Cargo.toml --example b09_three_phase`.

The Rust example now includes a grammar-directed recognizer/evaluator for D,
the original protected roots, arbitrary finite chain roots, and wrappers
`S w t`. It uses the inherited exact D solver for D slots, applies the explicit
finite-set transformers at protected roots, and tests event intersection
directly. This executable recognizer is not itself the bottom-up table
construction: regularity follows from the finite-state table argument above,
while the implementation is an executable cross-check of its dispatch and
summaries.

The example also materializes the finite chain table for every pair of
subsets `(A,B) ⊆ Q×Q`: the base row uses the proved `P_0` phase formula and
each later row applies `Pre_(n+1)(A,B) ∪ δ[δ(s,B),T_n(A,B)]`. Across the tested
algebras with `|Q|≤5`, all 32,256 actual slot/depth queries (depths 0–7) agree
with the recursive summary and concrete closures. This validates the finite
table recurrence on those inputs; the table is still a recurrence replay, not a
standalone bottom-up parser for arbitrary input trees.

### First-layer phase lag found in the postorder fold (N-R069)

The postorder fold's `ChainYState` stores the summary table associated with
its encoded `Y_n(d)`. The table at `Y_0(d)` is `T_0`, the exact `P_0` table.
Every application of the fixed `S S` prefix advances the index, so the state
for `Y_(n+1)(d)` must carry `T_(n+1)`, computed by one `b09ChainTableStep`
from the preceding table and `YState_n`. The earlier Rust branch reused `T_0`
on the first prefix because its `positive` flag was false, making a concrete
`P_1` fold return the `P_0` summary.

Exact two-state witness: use leaf state `0`, operation table
`[[1,0],[1,1]]`, and `d=w=(S S)`. Both slots are normal and have future set
`{1}`. The Lean recurrence gives `V(P_0)={1}`; `P_1` has the pre-root state
`1` and its root reduct has state `0`; its remaining inner `P_0` contraction
stays at state `0`. Thus `V(P_1)={0,1}`. The old fold returned `{1}`. The
standalone checker `search/examples/b09_phase_lag_check.py` enumerates this
exact contextual closure and computes the finite table rows. The checker also
audits the phase recurrence for all 32 two-state algebras, every pair of
subsets `A,B ⊆ Q`, and depths 1 through 8 (4,096 table-depth cases): the old
conditional update disagreed with the recurrence in 50 cases, while the
unconditional update matched every case. Under 128 MiB / three CPU seconds it
reproduced `Y_0={0}`, `Y_1={1}`, `T_0={1}`, `T_1={0,1}` at 23,844 KiB RSS /
0.02 seconds. This is table-recurrence corroboration, not execution of the
Rust fold. The Rust source is corrected to advance the table on every `S S`
layer and includes a `--phase-lag-only` regression mode. Replay the standalone
calculation with:

```sh
ulimit -v 131072; ulimit -t 3
/usr/bin/time -f 'max_rss_kib=%M elapsed_sec=%e' \
  python3 problems/wolfram-s-combinator/search/examples/b09_phase_lag_check.py
```

The focused Rust regression command, when the local compiler starts within
the unchanged cap, is:

```sh
ulimit -v 131072; ulimit -t 5
nix develop --offline .#search -c cargo run --offline --release --locked \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b09_three_phase -- --phase-lag-only
```

The corrected Rust source has not yet been compiled or run. The offline Nix
replay could not initialize under the existing 128 MiB virtual-memory cap;
the sandbox first denied its local daemon socket, and the approved retry
failed when the capped Nix GC could not expand its heap. A direct system
`rustc` retry under the same cap failed mapping its driver shared library.
No limit was raised. The earlier 448 fold comparisons remain evidence only
for their tested inputs and did not cover this algebra. Re-run the focused
regression under the same cap when a low-memory local toolchain path is
available; do not treat the correction as compiled evidence yet.

A postorder product-state evaluator now tracks inherited D summaries,
underapplied `S w` prefixes, chain-spine annotations `(V(d),YState_n,T_n)`, and
the extended future-state subset. Its local transitions update the Y map and
table at `S S` nodes, select a table row at the protected root, and apply the
wrapper transformer. The inherited D recognizer supplies D-state tags at
subtrees. On selected inputs from all 28 algebras, 448 chain/wrapper folds, 84
old-root folds, and 12 further nonnormalizing-chain folds matched concrete
closures. This exercises the bottom-up product transition against the exact D
evaluator. Lean now also proves the all-term `P_0` phase classification and
finite summary, defines the finite `P_0` table row, and proves that row matches
the summary sets. The table sequence theorem proves, for every finite algebra,
every `n`, every `d,w`, and every state `q`, that `q` is in the concrete future
state set of `P_n(d,w)` exactly when it is in the finite table entry selected by
the D-slot summaries. The pointwise Y-map update, Finset pre/post table update,
and finite product-state type are Lean-checked. These declarations audit to
permitted `[propext]`, `[Classical.choice]`, and `[Quot.sound]`; no `sorryAx`,
`Lean.ofReduceBool`, or `trustCompiler` appears. A standalone emitted DFA object
and a formal encoding of the inherited D grammar as that machine remain open.

Latest offline run: 51,072 original three-phase, 4,032 two-slot and 32,256
recursive-chain complete finite-closure comparisons passed. A further 64,680
grammar-recognizer/event-decision comparisons on protected roots and wrappers
matched complete closures. Bounded eight-round inclusion covered 955 original
three-phase, 1,215 two-slot and 11,044 chain states from nonnormalizing Zachos
slots; three further nonnormalizing compositions contributed 4,845 six-round
chain states. Bounded probes are regression evidence only. The Lean identities
give all-term soundness and completeness relative to the inherited D summary.

Next: formalize the product with the inherited regular D grammar as an explicit
bottom-up tree automaton and expose safe-tree membership as a reusable machine.
The exact table semantics and all-term recurrence are now proved; the bounded
Rust runs remain regression evidence only.

## 2026-12-07 — Explicit phase-index machine

`B09ThreePhase.lean` now defines the deterministic state transition
`b09ChainMachineStep` over the finite state `(Y-map, subset table)`, its initial
state, and its unary-depth run. `b09_chain_machine_run_exact` proves every run
state is exactly the previously defined Y-map and table sequence.
`b09_chain_machine_event_exact` connects table lookup to the exact future-state
set of `P_n(d,w)` for every finite detector algebra, all slot terms, every
depth, and each queried state. `b09_chain_machine_detector_exact` proves that
acceptance by any chosen subset of Q is equivalent to a reachable state in
that subset. The machine state type is finite for finite Q.
Lean replay: `bash scripts/check-lean.sh B09ThreePhase`; exact axiom audit for
the three new theorems is `[propext, Classical.choice, Quot.sound]`, with no
forbidden axioms.

This is a reusable finite-state machine for phase depth with inherited D-slot
summaries supplied as its two parameters. It is not yet a bottom-up automaton
that computes those summaries and recognizes the full D3/Dchain grammar over
arbitrary input trees. That compositional product and the safe-tree acceptance
interface remain the next formal obligation. Existing offline Rust closure and
recognizer comparisons remain regression evidence for the earlier recurrence;
they are not being counted as a test of this new Lean packaging.

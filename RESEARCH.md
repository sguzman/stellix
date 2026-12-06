# Campaign 4 — Wolfram S-combinator: scope and new frontier audit

Current sustained-research plan: [21-package universality portfolio](RESEARCH_PORTFOLIO.md)
and [campaign ledger](RESEARCH_CAMPAIGN_LEDGER.md). The owner resumed the
campaign on 2026-12-07; B06 is active, with current evidence in
[B06_ARCHIVE_DISPATCH.md](B06_ARCHIVE_DISPATCH.md) and
[the 2026-12-07 verification record](search/results/b06-positive-stack-reentry-2026-12-07.txt).
The latest zero-frame probe and frame-label decoder are recorded in
[its evidence file](search/results/b06-zero-frame-self-trace-2026-12-07.txt).
B04 evidence remains in
[B04_ACTIVE_CURSOR.md](B04_ACTIVE_CURSOR.md). A00 source reconciliation is in
[A00_PRIOR_ART_RECONCILIATION.md](A00_PRIOR_ART_RECONCILIATION.md), and A01/A02
formal evidence remains recorded in [A01Selector.lean](A01Selector.lean),
[A01_SELECTOR_EVIDENCE.md](A01_SELECTOR_EVIDENCE.md), and
[A02_CALLING_CONVENTION.md](A02_CALLING_CONVENTION.md). The latest external
research scan and its effect on the active architecture are recorded in
[LITERATURE_WATCH_2026-12-07.md](LITERATURE_WATCH_2026-12-07.md) and the
[pinned prior-art replay](FORAGE409_V2_LOCAL_REPLAY.md).
The B06 LaTeX draft was rebuilt twice locally in the pinned paper shell and
visually checked; build evidence is in the verification record above.

2026-11-28 UTC. Owner authorized this target after credible Sun campaign exhaustion; see ../oeis-308734/CLOSURE.md. This is the one active target. No external submission or prize claim. A new public formalization posted recently makes careful novelty and prize-scope triage essential.

## Exact challenge and sponsor interpretation

Official https://www.combinatorprize.org/ checked 2026-11-28: the site still displays USD 20,000 for a correct proof or disproof, awarded to the first satisfactory solution by the committee. Original work and contributor disclosure required; committee adjudication final. Display does not establish absence of pending submissions or guaranteed eligibility/payment. Sponsor's announcement of June 8, 2021, DOI 10.31855/7709b85c-8e6, https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/ , Basic Setup and Operation sections inspected. Pure finite S terms have one constant S and binary application, with contextual contraction ((S f) g) x -> (f x)(g x). Sponsor explicitly distinguishes direct halting from ongoing computation, considers encoding into a finite initial term, detection and decoding of an event during an evolution, and requires that auxiliary operations not themselves be universal. Evaluation order and multiway versus selected-path simulation are material; sponsor explicitly allows discretion on what constitutes a satisfactory resolution. No single formal interpretation should be silently promoted to official scope.

Known result: Johannes Waldmann, The Combinator S, Information and Computation 159 (2000), 2–21, DOI 10.1006/inco.2000.2874; abstract inspected, states decidability of normalizability and a regular tree-language characterization. Thus a uniform effective encoding that maps machine halting exactly to existence of an S normal form is impossible (reduce the halting problem). This does not refute event detection in nonhalting evolutions. Farrokh Vatan, arXiv:2210.12893, latest visible text dated March 22, 2026, https://arxiv.org/abs/2210.12893, argues K is not expressible in S alone; statement/intro inspected, full proof audit pending. No-K is not the same as impossibility of operational universality under the sponsor's ongoing-evolution interpretation.

## Crucial new competing work

Public community announcement posted Nov 26, 2026: https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682 . Public repository `main` was confirmed at `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`, committed 2026-11-27T16:30:39Z. The README reports an 82-page monograph, 202 transitive Lean 4.33.1 modules, and a Wolfram Language package. Initial prior-art review had not replayed the proof; as of 2026-12-03, Lemora compiled the complete program-free CTS module and imports from this pinned commit. See `FORAGE409_V2_LOCAL_REPLAY.md` for source hashes, command, exact theorem scope and limitations. The theorem claims have now been locally kernel-checked; resolution under the sponsor's auxiliary-computation caveat remains open.

Important exact theorem boundaries, from source inspection:
- grand_pure_s_tm_universality_and_readback: for arbitrary SourceTM and binary input, pure-S encoding, polynomial size bound, selected InvokeTrace iff source halts with tree automaton acceptance, sound reductions and readback, bounded microticks per selector invocation.
- grand_program_free_cts_universality: for arbitrary cyclic tag system and input, pure-S encoding reachable from a fixed seed, fixed bare-term pfSelect whose steps are sound contextual reductions, selected PFTrace halting equivalence and readback, polynomial leaf bound. This is not merely a single example or bounded empirical fit.
- grand_controller_separation_and_spurious_halts: in the same development a root-restarted walker with trivial leaf-splitting rule is claimed universal, and specific pure-S encodings admit arbitrary-payload shortcut paths to halt-like states in unrestricted multiway reduction. This makes separating the computational strength of the selection mechanism from S itself central.
- grand_zero_navigator_barriers_and_open_problems: includes stated decidability/normalization and fixed-order restrictions, plus finite-algebra and Boolean-gating barriers. Their exact hypotheses and proofs require audit.

A selector that takes only the bare term and terminates in O(tree size) for each step need not be innocuous when repeatedly coupled to a rewrite rule. Conversely, the sponsor explicitly considers evaluation order choices and nonuniversal detectors/decoders; do not assert that any controlled simulation is disqualified by default. Need identify whether the control is an independently universal machine, whether the particular event criterion is sound on unrestricted branches, and what restricted natural evaluator might actually establish. No official committee acceptance or rejection located. Do not claim this competing work is invalid, a full prize solution, or eligible for us to submit. Cite and attribute any reused results; do not copy its manuscript or code into Lemora.

## Initial campaign plan (one target)

W0 — Prior-art and specification audit: pin the public work and inspect its selector, detector, decoder, and trivial-rule separation theorem; read the monograph sections on intrinsic versus controlled universality, Waldmann and Vatan as required. Record a matrix of simulation notions with precise quantifiers and known boundaries. Determine if the challenge remains a meaningful independent target after that review; if already satisfactorily resolved, park rather than duplicate.

W1 — Independent minimal exact rewriting model: Rust and Lean syntax/contextual step, redex addresses, deterministic strategies, explicit resource bounds; cross-check small examples and core invariants, only after W0 clarifies overlap. No arbitrary brute-force search as proof. Use existing pinned Nix environment; no new dependency without justification.

W2 — Meaningful unresolved frontier: intrinsic fixed evaluation order or faithful multiway simulation without external universal control. Seek a concrete positive compiler or negative invariant matched to a precise notion, with separate encoder/detector/decoder conditions. Read sponsor scope before elevating results. Do not merely restate decidable termination or absence of K.

W3 — Proof review, Lean formalization and LaTeX manuscript for genuinely new substantive results. Stop for owner review on credible full prize solution. No official submission or prize contact without separate approval; no paid compute. The Forage409 program-free CTS theorem is now compiled locally from its pinned source and recorded as a credible selected-path solution candidate. Owner scope review is required on the controller's role under the official auxiliary-computation caveat before further campaign work. No committee acceptance or prize result is claimed.

## W0 controller audit

[CONTROLLER_AUDIT.md](CONTROLLER_AUDIT.md): exact selected-trace scope, data-aware controller, leaf-split regular-event decidability, bounded-size S event reachability, and explicit open frontier. Next independent rewrite model.

## W1 independent model

[REWRITE_MODEL.md](REWRITE_MODEL.md): independent Rust and Lean models, exact bounded reachability and leaf-split reference automaton. CI pending.

## W2-A regular separator certificates

[REGULAR_SEPARATORS.md](REGULAR_SEPARATORS.md): exact one-step relation, diagonal counterexample and regular-separator equivalence. General completeness unresolved. [Draft manuscript](paper/regular-separators.tex).

## W2-B bounded slices

[BOUNDED_SLICES.md](BOUNDED_SLICES.md): exact decidability and regular separators for finite event or safe slices within a checked regular invariant. General completeness remains open.

## W2-C exact infinite orbit

[ZACHOS_EVENTS.md](ZACHOS_EVENTS.md): finite macro-state algorithm deciding arbitrary regular events on the unique infinite Zachos orbit. Orbit recurrence attributed to inspected prior work. General separator completeness remains unresolved.

## W2-D tower configuration safety

[ZACHOS_CONFIGURATIONS.md](ZACHOS_CONFIGURATIONS.md): exact regular backward-event complement on a forward-closed infinite tower domain, effective separators for every negative instance in the domain. General S remains open.

## W2-E compositional domains

[COMPOSITIONAL_DOMAINS.md](COMPOSITIONAL_DOMAINS.md): exact regular safety for multiple independent redexes and guarded active duplication, including nonnormalizing arguments. General head activation remains open.

## W2-F protected skeletons

[PROTECTED_SKELETONS.md](PROTECTED_SKELETONS.md): general finite protected template extension principle and exact two-phase head activation. General symbolic explorer pending.

## W2-G symbolic certification

[SYMBOLIC_CERTIFICATION.md](SYMBOLIC_CERTIFICATION.md): total mathematical decision criterion for finite protected closures using Waldmann normalization, general budgeted symbolic explorer and exact conditional evaluation. Normalizer integration pending.

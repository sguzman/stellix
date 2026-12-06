# Research depth, formalization and publication policy

Owner clarification, 2026-11-27: broad autonomy to write code, scripts, Lean,
LaTeX, use free CI and other research tools as needed within Lemora's prize
research scope. No dependency on local environment. Existing Nix-first,
no paid compute, no external submissions/contact without approval rules remain.

## Candidate screening versus sustained research

Three initial passes are a screening checkpoint, not a cap or proof of
exhaustion. Assess prior frontier, methods, obstacles, feasibility and award
direction. A credible new direction merits a sustained campaign with named
milestones, multiple approaches, experiments, theory and formal verification.
Do not rotate merely because a numerical pass limit was reached. Maintain a
bounded active work set, normally one main campaign, and revisit parked
problems if new ideas arise or at the end of the initial queue screening.
Parked means deferred with a documented obstacle and revisit trigger, not
disproved, exhausted or permanently abandoned. Prior #647 and #7 passes were
preliminary screening; their notes and code remain available. On resumption,
finish #128's initial assessment and periodically reassess research depth and
priority; do not blindly march through candidates.

## Milestones and evidence

Every substantial intermediate mathematical result can be valuable even if it
does not resolve the prize question. Maintain milestone entries with exact
statements, hypotheses, proof status, known literature, novelty assessment,
reproducible evidence, limitations and follow-up. Distinguish conjecture,
experimental evidence, informal proof, kernel-checked proof, independently
validated result and verified novelty. Reproductions and routine verifiers
are infrastructure, not automatically publishable mathematics.

- Formalize promising lemmas, reductions, special cases and full proofs in
  Lean under each problem dossier; retain exact statements and audit axioms.
  If formalization is blocked, record why and the outstanding obligations.
- Create a LaTeX manuscript or research note at a meaningful milestone,
  even when the original conjecture remains open. Use a per-problem
  paper/ directory, bibliographic references, explicit theorem/proof boundaries
  and reproducibility instructions. Clearly label draft, conditional and
  unverified claims. No fabricated citations or novelty claims.
- Compile manuscripts with a pinned Nix environment and CI when needed;
  store source and verify build evidence. Keep a compact milestone and
  manuscript index so the owner can review promising publication candidates.
- Review existing literature before recommending a result for publication.
  Flag possible independent overlap and cite it. Document AI assistance and
  authorship decisions; external release, prize claims and journal submission
  still require owner approval. Intermediate progress is not automatically
  prize-eligible.

Owner paused research on 2026-11-27. Persist this policy only; resume work
when the owner directs continuation.

## Breakthrough stop checkpoint — owner instruction 2026-11-27

When a complete prize problem or substantive previously unresolved mathematical
milestone is established, stop the auto-continue campaign for owner review.
Persist the exact theorem, proof, independent verification status, Lean and
LaTeX evidence, and novelty caveats. Report clearly whether it is a full prize
solution or a restricted theorem. End with [[MILESTONE]] followed by
[[INPUT_REQUIRED]] on its own final line; do not use [[CONTINUE]] for this
checkpoint. Resume only on the owner's explicit continuation. Routine tests,
known reproductions, unverified conjectures and intermediate engineering work
are not breakthrough stops. For a credible complete solution candidate,
stop and report even if full verification remains pending, with the precise
remaining obligations. Do not claim a prize or novelty prematurely.

## Stop checkpoint clarification — 2026-11-27

After the owner asked whether #128 or #64 was solved, the assistant clarified that automatic stops should be reserved for credible complete prize-problem solutions, not restricted intermediate theorems. Owner then explicitly continued. Continue reporting and persisting intermediate milestones without stopping; stop for a credible full prize solution or a required human decision. This supersedes the broader intermediate milestone stop rule.

## Campaign 3 strategy — sustained target (2026-11-28 UTC)

Owner requested new candidates and questioned rapid carousel rotation. Switch execution to one primary problem with competing approaches pursued within that problem. The shortlist is a selection aid, not a queue of automatically activated targets. No fixed pass count, no arbitrary time/turn quota, and no rotation merely because an initial proof route failed. Use explicit milestones: exact statement and literature replication; reusable exact computational and formal infrastructure; approach tree with assumptions and failure certificates; targeted theorem attempts; independent proof review and complete kernel verification when possible. Prioritize meaningful analytic or structural advances over repeated easy finite controls. Keep candidate-wide open obligations and a record of what would change the next decision. Reassess at substantive checkpoints; stop if concrete avenues truly exhausted, or upon credible complete prize solution, and do not promise indefinite success. No external submissions, prize claims, paid compute or contact. Current selection is Sun A308734; owner may redirect before execution.

Owner confirmation 2026-11-28: exhaust credible Sun A308734 approaches thoroughly before switching to Wolfram S-combinator. Wolfram is the authorized next sustained target after genuine exhaustion, not a parallel active campaign. Preserve all negative results and approach dependencies; no automatic pass quota.

## Left to Solve delivery authorization — owner instruction 2026-11-28 UTC

The owner requests that Lemora deliver and update their Left to Solve contributions
under GitHub account `sguzman`. The standing verified-submission authorization and
credit reconciliation requirements in AGENTS.md supersede the earlier external
submission prohibition solely for eligible in-scope Left to Solve contributions.
The credible full prize-solution review checkpoint remains mandatory before public
submission; prize claims, journal submission, unrelated releases, paid compute and
external contact remain separately approval-gated. Continue the sustained Sun
campaign and its authorized successor; do not rotate or pursue unrelated problems
merely to accumulate points. A local Lean result is not credited until the official
platform confirms the applicable acceptance and credit.

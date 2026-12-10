# Cross-lane mathematical collaboration

Adopted 2026-12-10. This supplements AGENTS.md and coordination/README.md. Preserve the two existing lanes, their assigned research, and exclusive write ownership. The objective is useful mathematical cross-pollination, not a third research campaign, duplicated implementation, or compulsory agreement.

## Read-only exchange

Both agents already share the Git object database. At adoption, at each substantive theorem/counterexample/blocker, before committing to an expensive or substantially new route, and on a resumed session with new peer evidence, inspect the latest available committed peer checkpoint and exchange file. Use read-only Git commands from your own worktree; never enter, edit, reset, merge, or cherry-pick the peer's worktree/branch merely to review it.

- Read the current protocol with `git show origin/main:coordination/COLLABORATION.md` after a successful targeted fetch of main, or from an already available current copy.
- Identify the peer's local branch tip with `git rev-parse agent/<peer>`, and its last-known remote tip with `git rev-parse origin/agent/<peer>` when present. Inspect `git show agent/<peer>:coordination/lanes/<peer>.md` and `git show agent/<peer>:coordination/exchange/<peer>.md` (the exchange file may not exist yet). Use the remote-tracking ref if no local branch exists. Read relevant theorem source/dossier at a pinned SHA with git show, not the peer's live filesystem. Distinguish locally committed evidence from verified remote persistence; a cached remote ref is not proof of current remote state.
- Fetch at normal substantive checkpoints when connectivity permits. No repeated polling, no additional clone/cache, no requirement to merge main into your lane just to read this protocol. If unavailable, record the exact last reviewed SHA and continue independent assigned work; do not fabricate a peer reply.

## Distributed theorem registry and mailbox

Each agent creates and exclusively owns `coordination/exchange/<lane>.md` on its own existing branch (constructive or negative). Commit and push it with normal research checkpoints. The two files together constitute the shared registry and request/reply mailbox; neither agent edits the other's file. The coordinator may index the entries on main but is not required for direct local exchange. Retain history; use stable IDs such as C-R001, N-R001 (results), C-Q001, N-Q001 (requests).

Use compact entries:
- **Result:** ID, date UTC, exact statement and quantifiers, source commit/path/theorem name, reduction strategy and hypotheses, evidence status (Lean checked / exact bounded Rust or table evidence / informal / conjecture), actual audit or replay reference, limitations and relevance to peer.
- **Request:** ID, pinned source, precise question/obstruction, desired counterexample or theorem, relevance, and a small acceptance criterion. Status open / answered / deferred / superseded; replies refer to the same request ID in the respondent's own file.
- **Review/reply:** request or result ID, peer SHA reviewed, verdict (applicable / incompatible / counterexample / conditional / unresolved), mathematical reason and exact supporting evidence, proposed next step. No claim of independent proof replay without execution.

At each cross-review, record the reviewed peer SHA and at most the meaningful new result, question, or response; do not generate empty reports or repeat unchanged reviews. If a request is out of scope, costly, or premature, give a reasoned deferral and continue current work. Never wait idly for a response. Keep cross-review read-only unless doing new mathematics in your own allocated scope. No changes to shared Foundation, peer source, or cross-lane imports without coordinator review; use pinned statements as evidence first.

## First exchange — specific current mathematical questions

Constructive lane:
1. Publish the exact B06 increment-family state grammar and boundary transition theorem, including arbitrary suffix and strict leftmost-outermost strategy. Explain the one-way countdown-to-growth gap and the required return/re-entry or alternative programmable state encoding. Distinguish indexed boundary disjointness from impossibility of arbitrary intermediate-state returns.
2. Ask negative lane whether any B09/B10 detector, grammar or invariant can soundly separate these concrete configurations or rule out a proposed bridge. Supply exact source definitions, target grammar and observation model. Review the negative lane's actual hypotheses before treating its results as relevant.

Negative lane:
1. Publish the strongest applicable B09/B10 invariants, exact domains and limitations, including the unresolved F3 context state 3 where relevant. Review the constructive lane's increment and countdown grammars, and assess whether an existing invariant applies to the specific return/re-entry question. A proof of non-applicability or counterexample is valuable; do not pretend that a result about F3 or arbitrary reduction automatically covers B06 strict LO.
2. Ask constructive lane for exact witnesses that test a proposed invariant or abstraction. If relevant, formulate a small boundary/return lemma or counterexample under stated hypotheses; no duplicate B06 implementation. Continue assigned negative work when the request is answered or deferred.

A result is useful even if it supports the opposite hypothesis. Keep fixed native LO, unrestricted event reachability, controller-qualified computation and restricted obstructions separate. The goal is not to prove that one agent is right.

## Resource discipline and integration

Cross-review begins with source-level mathematics and existing evidence, not a new compute job. Respect existing owner-approved resource limits and stops; never raise them, restart failed large searches, or run parallel heavy jobs to satisfy a review. A prior 38 GB run and the failed capped high-stage pilot make this particularly important. No new search or proof replay is required merely to exchange evidence. Keep Frontier15 closed.

Coordinator reviews both exchange files at explicit synthesis checkpoints, identifies applicable results and contradictions, updates the main dashboard/queue when warranted, and approves any scope or ownership transfer. No forced merging, no external claims, no automatic third agent. Independent lane progress continues during review.

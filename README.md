# Stellix

Dedicated research into the computational universality of the pure S combinator.

`S x y z → (x z)(y z)`. No K, I, external universal scheduler, or unproved machine instruction may be silently assumed. Primary target: faithful computation under a fixed ordinary reduction strategy (strict leftmost-outermost); independent negative and regular-observation results remain valuable. No solution, novelty, prize eligibility, or acceptance is claimed.

## Start here

- [Current state](STATE.md): latest mathematical checkpoint and remaining obligations.
- [Campaign dashboard](research/CAMPAIGNS.md): all 21 inherited research packages and assignments.
- [Agent contract](AGENTS.md), [parallel work instructions](coordination/README.md), [task queue](coordination/QUEUE.md).
- [Migration and provenance](MIGRATION.md): exact source commit, import verification and limitations.
- [original research dossier](problems/wolfram-s-combinator/), [portfolio](problems/wolfram-s-combinator/RESEARCH_PORTFOLIO.md), [campaign ledger](problems/wolfram-s-combinator/RESEARCH_CAMPAIGN_LEDGER.md), [papers](problems/wolfram-s-combinator/paper/).

The original directory layout is deliberately retained to preserve working relative paths, Lean namespaces, and reproducibility. Historical Lemora documents are evidence, not current instructions.

## Local bootstrap — one clone, on-demand agents

Create a common parent folder and clone Stellix once inside it (reuse existing clone if available). Start each Codex session in that parent folder, tell it its lane, and point it to [agent bootstrap](coordination/BOOTSTRAP.md). The agent creates or resumes only its own worktree using `bash scripts/start-agent.sh <lane>` from the original checkout. Worktree creation is local; no additional clone or fetch required. The agent locates the existing pinned Lemora Mathlib workspace, verifies its own environment, and works in its own directory. No dedicated setup session needed.

Use [coordinator prompt](coordination/prompts/coordinator.md) for strategic chat-based research. See [queue](coordination/QUEUE.md) for exclusive lane assignments.

## Research maturity at handoff

14-leaf finite census complete computationally (6,690,390 divergent marked origins, zero unresolved); all 183 exceptional protections individually Lean-verified in inherited records. B06 constructive architecture is active. General universality/non-universality remains open. No external submission or prize claim without owner review.

# Multi-agent coordination

Two independent local research lanes, one integration authority (owner/chat coordinator). The chat coordinator handles strategic review and high-level research rather than competing with either local lane. No two agents edit the same branch or shared mathematical module concurrently. Each agent works in its own Git worktree, so files, branch and Rust target directory are isolated while Git objects and Nix store are shared.

## Start and cache

Follow [BOOTSTRAP.md](BOOTSTRAP.md). Clone once in a common parent folder, launch each Codex session in that parent, and assign a lane. Each agent runs `bash scripts/start-agent.sh <lane>` in the original checkout, then changes into its own printed worktree. No mandatory setup session or fetch during worktree creation. Reuse existing pinned cache; local smoke checks remain required. Additional lanes need non-overlapping queue assignments. For strategic chat work see [coordinator prompt](prompts/coordinator.md).

## Coordination rules

- C-B06 owns constructive file edits and its ledger, N-B09 owns new independent files (new Lean file, separate Rust example/module if necessary, own notes). Shared Foundation, existing search library, root configs and documentation require coordination before modification. New independent modules should import or use stable definitions rather than duplicate them without explanation.
- Owner assigns initial lanes. Before switching, post checkpoint and proposed next ID; coordinator updates queue. Do not claim another lane based on stale local files. Both agents fetch origin and review the other lane's latest commit/PR summaries at substantive milestones.
- Each lane owns `coordination/lanes/<lane>.md` and creates proof/experiment dossiers. Push branch without force and open PR; include theorem statements, proof/axiom status, exact commands, resource limits, counterexamples, blockers, remaining obligations. Main integration only by coordinator after review. Historical inherited logs cannot be counted as new verification.
- Separate research from review: cross-review exact results, not competing edits. If work overlaps, stop conflicting changes, communicate on PR, and agree ownership.
- Owner can pause either lane by stopping its local process; first persist and push the checkpoint when practical. No auto-continue scripts/browser automation. No agent is assumed running until owner launches it.

## Mathematical collaboration

The [mandatory cross-lane protocol](COLLABORATION.md) defines a distributed theorem registry, request/reply mailbox, read-only peer review from the shared Git database, and the first B06/B09/B10 exchange. Follow it without merging peer branches or waiting on replies.

## Human acceptance

Migration verified, fresh checkout or reused pinned environment smoke passes, both distinct worktrees exist, agents report initial baseline SHA and scope. No new mathematics is required to accept bootstrap.

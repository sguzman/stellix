# Multi-agent coordination

Two independent research lanes, one integration authority (owner/coordinator). No two agents edit the same branch or shared mathematical module concurrently. Each agent works in its own Git worktree, so files, branch and Rust target directory are isolated while Git objects and Nix store are shared.

## Start

After import receipt and local bootstrap:

```sh
bash scripts/create-worktrees.sh
```

This creates sibling directories `stellix-constructive` and `stellix-negative` from origin/main with distinct local branches, refusing existing paths. Open one terminal in each and start `codex`. Give the respective prompt in coordination/prompts/. No need for multiple repos or duplicate Git clones. You may instead use separate clones on different machines. This does not launch agents automatically.

## Cache and compute

On the existing EndeavourOS host, reuse the stopped Lemora's already verified .workspace if its pins match the imported config. Run `bash scripts/link-workspace.sh /absolute/path/to/lemora/.workspace` in each worktree; it refuses overwriting an existing workspace. Before linking, verify that the existing source checkout's config files match Stellix's imported config and that no old agent is writing to the cache. Never move/delete that cache. Nix store is shared automatically.

Run setup and Lean commands through `bash scripts/locked-lean.sh setup` or `bash scripts/locked-lean.sh lean PATH` when sharing the workspace; the lock serializes cache-affecting operations. Rust and paper builds can run independently. Use small targeted tests, memory caps, separate build paths. Do not run unlocked setup against a shared cache. If no prepared cache exists, one coordinator prepares it; other agents wait or work independently without Lean until ready.

## Coordination rules

- C-B06 owns constructive file edits and its ledger, N-B09 owns new independent files (new Lean file, separate Rust example/module if necessary, own notes). Shared Foundation, existing search library, root configs and documentation require coordination before modification. New independent modules should import or use stable definitions rather than duplicate them without explanation.
- Owner assigns initial lanes. Before switching, post checkpoint and proposed next ID; coordinator updates queue. Do not claim another lane based on stale local files. Both agents fetch origin and review the other lane's latest commit/PR summaries at substantive milestones.
- Each lane owns `coordination/lanes/<lane>.md` and creates proof/experiment dossiers. Push branch without force and open PR; include theorem statements, proof/axiom status, exact commands, resource limits, counterexamples, blockers, remaining obligations. Main integration only by coordinator after review. Historical inherited logs cannot be counted as new verification.
- Separate research from review: cross-review exact results, not competing edits. If work overlaps, stop conflicting changes, communicate on PR, and agree ownership.
- Owner can pause either lane by stopping its local process; first persist and push the checkpoint when practical. No auto-continue scripts/browser automation. No agent is assumed running until owner launches it.

## Human acceptance

Migration verified, fresh checkout or reused pinned environment smoke passes, both distinct worktrees exist, agents report initial baseline SHA and scope. No new mathematics is required to accept bootstrap.

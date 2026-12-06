# Start local agents

Stellix contains the verified source import. The local computer is the only place where your existing Mathlib workspace and Codex sessions exist. A worktree is another checked-out directory of the same Git repository, on its own branch. Shared Git object database and Nix store; independent working files, branch, Rust build directory, and generated Lean modules.

## Default: start each agent from a common parent folder

Choose a parent directory such as stellix-workspace. Clone Stellix once inside it, as stellix. If an existing clone is available, reuse it instead of cloning again. Start every Codex session in the parent folder. Give each session a distinct assigned lane (constructive or negative).

The agent, not the owner, runs from the original checkout:

```sh
cd stellix
bash scripts/start-agent.sh constructive
```

For the other agent use negative. Read the printed WORKTREE path, change into it and read the matching coordination/prompts/<lane>.md. The script creates or resumes only the requested worktree, using local Git objects and serializing worktree operations. It performs no fetch or clone and tries to link the matching existing Mathlib workspace. The agent can pass an explicit Lemora checkout or .workspace as the second argument if necessary. Never download another cache without owner approval.

Each agent runs its own `bash scripts/agent-bootstrap.sh <lane>` in its worktree. Record exact smoke results and baseline. If connectivity fails, preserve local checkpoints and continue already assigned work only on a verified local baseline, recording remote reconciliation pending; retry fetch/push at substantive checkpoints when connectivity returns. Do not assume a failed push reached GitHub. No repeated polling, duplicate clones, or second setup session.

The previous setup-agents.sh remains available but is optional. Additional agents are possible using distinct branches and worktrees; allocate a non-overlapping queue package first. Never have two active sessions on the same lane.

## Verification during iteration

Local-first verification: run targeted pinned Rust tests, Lean kernel/axiom checks, and relevant manuscript builds using the existing local Nix tools and caches. Local CI/check scripts are the normal iteration gate. GitHub is primarily durable storage and coordination; remote Actions are supplementary only, used when a specific independent verification or release need justifies them. Do not trigger or poll remote CI routinely, wait for unrelated CI, or block verified local research on GitHub connectivity. Preserve local commits and exact test evidence and reconcile remote persistence when connected.

- Lean: `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` (module dependencies in order; choose relevant modules only, not all by default). For the negative lane, use `bash scripts/check-lean.sh Foundation NewB09Module` if importing Foundation. Audit exact theorem names and axiom lines; compilation alone is not full proof verification.
- Rust: `nix develop .#search -c cargo test --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml TEST_FILTER`. Keep target directory per worktree, do not point CARGO_TARGET_DIR into shared .workspace.
- Manuscripts: pinned paper shell, outputs under the lane's own .stellix/ directory.
- Shared-cache operations use scripts/locked-lean.sh or check-lean.sh. No old Lemora agent writing concurrently to that workspace.

The chat coordinator works on GitHub, not your local filesystem; it can inspect pushed branches, review mathematical arguments, propose independent strategies and merge reviewed PRs. It cannot see unpushed changes or control local Codex processes. Agents push evidence before asking for integration.

For the first push of a lane, use `git push -u origin HEAD:refs/heads/agent/constructive` or `git push -u origin HEAD:refs/heads/agent/negative` (matching your lane). Never use `git push origin main` from a research lane. Later pushes use the established tracking branch.

No agent starts automatically. No assumption of local smoke success until the agents execute it.

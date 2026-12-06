# Start local agents

Stellix contains the verified source import. The local computer is the only place where your existing Mathlib workspace and Codex sessions exist. A worktree is another checked-out directory of the same Git repository, on its own branch. Shared Git object database and Nix store; independent working files, branch, Rust build directory, and generated Lean modules.

## One-time setup (delegate to a Codex session in the primary Stellix checkout)

Read this file and AGENTS.md; run:

```sh
bash scripts/setup-agents.sh
```

Auto-discovers the existing Lemora workspace at the sibling checkout or the path recorded in prior research ($HOME/Code/Math/lemora/.workspace). An explicit path to Lemora or its .workspace is accepted if needed. No duplicate Mathlib download is started by default. If discovery fails, locate the existing checkout before asking the owner; only use --fresh with explicit authorization if no reusable workspace exists. Do not remove, relocate or overwrite caches. The script creates or validates both sibling worktrees and links the same pinned workspace. Stop on mismatches, do not reset local branches.

## Launch each agent

Open a separate terminal in each printed directory and start Codex. Give the corresponding prompt:

- constructive: `coordination/prompts/constructive.md`
- negative: `coordination/prompts/negative.md`

Each agent runs `bash scripts/agent-bootstrap.sh constructive` or `bash scripts/agent-bootstrap.sh negative` itself. It checks branch, import ancestry, cache pins, Mathlib smoke, and the Rust library tests. It records a local receipt under .stellix/bootstrap; agents commit a concise verification record to their own lane file. Existing local Mathlib cache is reused; setup does not run a new exhaustive census. If the pinned smoke fails, agents preserve the log and fix only the diagnosed issue; no blind repeated downloads or bypassing the verification gate.

## Verification during iteration

- Lean: `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` (module dependencies in order; choose relevant modules only, not all by default). For the negative lane, use `bash scripts/check-lean.sh Foundation NewB09Module` if importing Foundation. Audit exact theorem names and axiom lines; compilation alone is not full proof verification.
- Rust: `nix develop .#search -c cargo test --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml TEST_FILTER`. Keep target directory per worktree, do not point CARGO_TARGET_DIR into shared .workspace.
- Manuscripts: pinned paper shell, outputs under the lane's own .stellix/ directory.
- Shared-cache operations use scripts/locked-lean.sh or check-lean.sh. No old Lemora agent writing concurrently to that workspace.

The chat coordinator works on GitHub, not your local filesystem; it can inspect pushed branches, review mathematical arguments, propose independent strategies and merge reviewed PRs. It cannot see unpushed changes or control local Codex processes. Agents push evidence before asking for integration.

For the first push of a lane, use `git push -u origin HEAD:refs/heads/agent/constructive` or `git push -u origin HEAD:refs/heads/agent/negative` (matching your lane). Never use `git push origin main` from a research lane. Later pushes use the established tracking branch.

No agent starts automatically. No assumption of local smoke success until the agents execute it.

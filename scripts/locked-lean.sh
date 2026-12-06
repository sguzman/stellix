#!/usr/bin/env bash
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cd "$root"
mkdir -p .workspace
lock="$(realpath .workspace)/.stellix-lean.lock"
exec flock "$lock" nix develop -c lemora "$@"

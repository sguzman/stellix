#!/usr/bin/env bash
set -euo pipefail
die() { printf 'lemora: %s\n' "$*" >&2; exit 1; }
root="$(git rev-parse --show-toplevel 2>/dev/null)" || die "run from the Lemora checkout"
config="$root/config/upstream.json"
[[ -f "$config" && -f "$root/scripts/lemora.sh" ]] || die "run from the Lemora checkout, not an upstream checkout"
work="$root/.workspace"
fc="$work/formal-conjectures"
export ELAN_HOME="$work/elan"
# Resolve Nix's elan shims before any user-managed Lean installation.
export PATH="$(dirname "$(command -v elan)"):$PATH"
export OMA_FC="$fc"
export OMA_SITE="$(jq -er .site "$config")"
oma_rev="$(jq -er .oma.commit "$config")"
oma="$work/oma-lite/$oma_rev"
manifest="$root/config/oma-lite.json"
[[ "$(jq -er .revision "$manifest")" == "$oma_rev" ]] || die "OMA manifest revision mismatch"
fc_rev() { jq -er '.meta.upstreamCommit' "$oma/data/catalog.json"; }
retry() {
  local attempt
  for attempt in 1 2 3 4; do
    if "$@"; then return 0; fi
    printf 'lemora: attempt %s/4 failed: %s\n' "$attempt" "$1" >&2
    if [[ "$attempt" != 4 ]]; then sleep "$((attempt * 3))"; fi
  done
  return 1
}
fetch_oma() {
  local rel="$1" dest="$oma/$1" hash url part attempt rc
  hash="$(jq -er --arg p "$rel" '.files[$p]' "$manifest")"
  url="https://raw.githubusercontent.com/GuillaumeBAUD-coder/open-math-agents/$oma_rev/$rel"
  mkdir -p "$(dirname "$dest")"
  if [[ -f "$dest" && "$(git hash-object "$dest")" == "$hash" ]]; then return; fi
  part="$dest.part"
  printf 'lemora: fetching %s (verified blob)\n' "$rel" >&2
  for attempt in 1 2 3 4; do
    if [[ -f "$part" && "$(git hash-object "$part")" == "$hash" ]]; then
      mv -f "$part" "$dest"; return
    fi
    rc=0
    curl --http1.1 --fail --location --show-error --progress-bar --connect-timeout 30 --speed-time 60 --speed-limit 1 --continue-at - --output "$part" "$url" || rc=$?
    if [[ -f "$part" && "$(git hash-object "$part")" == "$hash" ]]; then
      mv -f "$part" "$dest"; return
    fi
    if [[ "$rc" == 33 || "$rc" == 0 || "$rc" == 22 ]]; then
      # A server may reject Range requests, or the completed file may have a wrong hash.
      # Restart this one file only, not the rest of the workspace.
      rm -f -- "$part"
    fi
    printf 'lemora: file not yet verified (%s/4): %s\n' "$attempt" "$rel" >&2
    if [[ "$attempt" != 4 ]]; then sleep "$((attempt * 3))"; fi
  done
  die "download failed: $rel; rerun to reuse completed files"
}
browse() { fetch_oma data/catalog.json; }
checker_files() {
  local rel
  for rel in data/placeholders.json tools/check.sh tools/lint.py tools/oma_audit.lean; do
    fetch_oma "$rel"
  done
}
checkout_pin() {
  local dest="$1" url="$2" rev="$3" mode="${4:-retry}"
  [[ "$rev" =~ ^[0-9a-f]{40}$ ]] || die "invalid commit pin: $rev"
  if [[ ! -e "$dest" ]]; then mkdir -p "$dest"; fi
  if [[ -d "$dest" && ! -e "$dest/.git" && -z "$(ls -A -- "$dest")" ]]; then
    git init -q "$dest"
    git -C "$dest" remote add origin "$url"
  fi
  [[ -d "$dest/.git" ]] || die "$dest is not a Git checkout"
  [[ "$(git -C "$dest" remote get-url origin)" == "$url" ]] || die "unexpected origin at $dest"
  if [[ "$(git -C "$dest" rev-parse HEAD 2>/dev/null || true)" == "$rev" ]]; then
    return
  fi
  [[ -z "$(git -C "$dest" status --porcelain)" ]] || die "checkout has changes: $dest"
  if ! git -C "$dest" cat-file -e "$rev^{commit}" 2>/dev/null; then
    if [[ "$mode" == once ]]; then
      git -C "$dest" -c http.version=HTTP/1.1 fetch --progress --depth=1 --no-tags origin "$rev" || die "fetch interrupted at $dest; existing workspace retained; rerun lemora deps"
    else
      retry git -C "$dest" -c http.version=HTTP/1.1 fetch --progress --depth=1 --no-tags origin "$rev"
    fi
  fi
  git -C "$dest" checkout --detach "$rev"
}
require_prepared() {
  [[ -f "$oma/data/catalog.json" && -f "$fc/lean-toolchain" ]] || die "run lemora prepare first"
  [[ "$(git hash-object "$oma/data/catalog.json")" == "$(jq -er '.files["data/catalog.json"]' "$manifest")" ]] || die "OMA catalogue hash mismatch"
  [[ "$(git -C "$fc" rev-parse HEAD)" == "$(fc_rev)" ]] || die "Formal Conjectures revision mismatch"
}
prepare() {
  mkdir -p "$work"
  browse
  checker_files
  printf 'lemora: preparing Formal Conjectures checkout\n' >&2
  checkout_pin "$fc" "$(jq -er .formalConjectures.url "$config")" "$(fc_rev)"
  require_prepared
  (
    cd "$fc"
    toolchain="$(cat lean-toolchain)"
    installed="$(elan toolchain list)"
    if printf '%s\n' "$installed" | awk '{print $1}' | grep -Fx -- "$toolchain" >/dev/null; then
      printf 'lemora: reusing installed toolchain %s\n' "$toolchain" >&2
    else
      retry elan toolchain install "$toolchain"
    fi
    # Verify the exact named toolchain, not an unrelated default.
    elan run "$toolchain" lean --version
    elan run "$toolchain" lake --version
  )
}
dependency_rows() {
  local mf="$fc/lake-manifest.json"
  [[ -f "$mf" ]] || die "missing pinned Lake manifest"
  jq -er '
    if .packagesDir != ".lake/packages" or (.packages | type) != "array" then
      error("unexpected Lake manifest layout")
    else .packages[] |
      if .type != "git" or (.name | test("^[A-Za-z0-9_]+$") | not)
        or (.rev | test("^[0-9a-f]{40}$") | not)
        or (.url | startswith("https://github.com/") | not)
      then error("unsupported dependency entry")
      else [.name, .url, .rev] | @tsv end
    end' "$mf"
}
prepare_deps() {
  require_prepared
  local rows name url rev
  rows="$(dependency_rows)" || die "cannot read pinned Lake dependencies"
  while IFS=$'\t' read -r name url rev; do
    printf 'lemora: dependency %s (%s)\n' "$name" "$rev" >&2
    checkout_pin "$fc/.lake/packages/$name" "$url" "$rev" once
  done <<< "$rows"
}
require_deps() {
  require_prepared
  local rows name url rev dest
  rows="$(dependency_rows)" || die "cannot read pinned Lake dependencies"
  while IFS=$'\t' read -r name url rev; do
    dest="$fc/.lake/packages/$name"
    [[ -d "$dest/.git" && "$(git -C "$dest" rev-parse HEAD 2>/dev/null || true)" == "$rev" ]] ||
      die "missing pinned dependency $name; run lemora deps first"
  done <<< "$rows"
}
fetch_cache() {
  prepare_deps
  printf 'lemora: fetching Mathlib cache; existing cache files retained\n' >&2
  (cd "$fc"; lake exe cache get "$@") || die "Mathlib cache command failed; rerun lemora cache to reuse completed downloads"
}
smoke() {
  require_prepared
  (cd "$fc"; lean "$root/tests/Smoke.lean")
}
case "${1:-help}" in
  browse) browse ;;
  prepare) prepare ;;
  deps) prepare_deps ;;
  setup)
    prepare
    fetch_cache
    smoke
    (cd "$fc"; lake env lean "$root/tests/MathlibSmoke.lean")
    ;;
  cache) shift; fetch_cache "$@" ;;
  smoke) smoke ;;
  mathlib-smoke) require_deps; (cd "$fc"; lake env lean "$root/tests/MathlibSmoke.lean") ;;
  doctor)
    printf 'Nix-provided tools:\n'
    for tool in elan lean lake git gh curl jq python3; do command -v "$tool" || exit 1; done
    if [[ -f "$oma/data/catalog.json" && -f "$fc/lean-toolchain" ]]; then
      require_prepared
      printf 'OMA: %s\nFormal Conjectures: %s\nToolchain: %s\n' "$oma_rev" "$(fc_rev)" "$(cat "$fc/lean-toolchain")"
      (cd "$fc"; lean --version; lake --version)
    else printf 'Upstream not prepared. Run lemora prepare.\n'; fi
    ;;
  catalog)
    browse
    kind="${2:-open}"
    jq -r --arg kind "$kind" '[.problems[] | select($kind == "any" or .kind == $kind) | {id, title, kind, difficulty}] | sort_by(.difficulty // 999) | .[] | [.id, .kind, (.difficulty // "unknown"), .title] | @tsv' "$oma/data/catalog.json"
    ;;
  brief)
    id="${2:-}"
    [[ "$id" =~ ^[A-Za-z0-9_.-]+$ ]] || die "usage: lemora brief ID"
    curl --http1.1 --fail --silent --show-error --location --retry 3 --connect-timeout 20 --max-time 120 "$OMA_SITE/p/$id/agent.txt"
    ;;
  lean)
    require_deps
    [[ $# == 2 ]] || die "usage: lemora lean FILE"
    src="$(realpath "$2")"
    (cd "$fc"; lake env lean "$src")
    ;;
  check)
    require_deps
    [[ $# == 2 ]] || die "usage: lemora check submissions/proofs/ID.lean"
    rel="${2#submissions/}"
    [[ "$2" == "submissions/$rel" && "$rel" =~ ^proofs/[A-Za-z0-9_.-]+\.lean$ ]] || die "invalid submission path"
    id="$(basename "$rel" .lean)"
    jq -e --arg id "$id" 'any(.problems[]; .id == $id)' "$oma/data/catalog.json" >/dev/null || die "lightweight checker supports direct catalogue proofs only; use the official full checker for statements and reductions"
    checker_files
    src="$root/submissions/$rel"
    [[ -f "$src" && ! -L "$src" ]] || die "missing regular candidate: $src"
    cd "$oma"
    [[ ! -e "$rel" && ! -L "$rel" ]] || die "upstream already contains $rel; refusing to overwrite"
    mkdir -p "$(dirname "$rel")"
    cp -- "$src" "$rel"
    trap 'rm -f -- "$rel"' EXIT
    bash tools/check.sh "$rel"
    ;;
  help|-h|--help)
    cat <<'EOF'
lemora browse         Download only the pinned Lean catalogue (~3.6 MB)
lemora prepare        Download minimal checker, Formal Conjectures and exact Lean toolchain (no Mathlib cache)
lemora deps           Fetch pinned Lake dependencies separately (shallow, no retry loop)
lemora setup          Prepare, fetch pinned dependencies/cache, run both smoke tests
lemora doctor         Print environment and upstream versions
lemora cache [MODULE...] Fetch Mathlib cache (optional module targets)
lemora smoke          Verify core Lean
lemora mathlib-smoke  Verify Mathlib
lemora catalog [kind] List pinned catalogue (open, known, any); status may be stale
lemora brief ID       Read a live problem brief without acquiring a lease
lemora lean FILE      Compile a local research file in the Formal Conjectures environment
lemora check PATH     Check a direct catalogue proof using the pinned official checker
EOF
    ;;
  *) die "unknown command: $1" ;;
esac

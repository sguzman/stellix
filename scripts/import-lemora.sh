#!/usr/bin/env bash
set -euo pipefail
pin=c2c1347a4e48f2b2ec927b996bb862bfc9762360
prefix=problems/wolfram-s-combinator
expected=b7b99384fb1f586b6c623eb526b2bbd6134540d1
source=${1:-https://github.com/sguzman/lemora.git}
if [[ "$source" != https://* ]]; then source="$(realpath "$source")"; fi
root="$(git rev-parse --show-toplevel)"
cd "$root"
[[ -z "$(git status --porcelain)" ]] || { echo "Clean Stellix checkout required" >&2; exit 1; }
[[ "$(git branch --show-current)" == main ]] || { echo "Import only on main" >&2; exit 1; }
[[ ! -f archive/lemora/IMPORT_RECEIPT.md ]] || { echo "Receipt exists; do not overwrite research"; exit 0; }
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
git init -q "$tmp"
git -C "$tmp" fetch --no-tags --progress "$source" "$pin" 06bf581f2bdf782b17e15bf19da7dec5dc14f62e 06d9ab37277922480954a3823aa9abb2a9e37997 350e4c91277aba787ae71e0697a683fa9bf87bdd fdb878d08ece73b76301bdbb11bdcbc6d6c2fc6f
git -C "$tmp" checkout --detach "$pin"
[[ "$(git -C "$tmp" rev-parse "$pin:$prefix")" == "$expected" ]] || { echo "Source tree mismatch"; exit 1; }
if git cat-file -e "HEAD:$prefix" 2>/dev/null; then
  [[ "$(git rev-parse "HEAD:$prefix")" == "$expected" ]] || { echo "Existing directory differs; refusing overwrite"; exit 1; }
else
  split="$(git -C "$tmp" subtree split --prefix="$prefix" "$pin")"
  [[ "$(git -C "$tmp" rev-parse "$split^{tree}")" == "$expected" ]] || { echo "Split tree mismatch"; exit 1; }
  git fetch --no-tags "$tmp" "$split"
  git subtree add --prefix="$prefix" -m "Import complete S-combinator history from Lemora $pin" "$split"
fi
actual="$(git rev-parse "HEAD:$prefix")"
[[ "$actual" == "$expected" ]] || exit 1
count="$(git ls-tree -r "HEAD:$prefix" | wc -l | tr -d ' ')"
[[ "$count" == 318 ]] || exit 1
mkdir -p archive/lemora/workflows archive/lemora/editorial
# Retain exact build pins and compatibility tooling.
git -C "$tmp" archive "$pin" -- flake.nix flake.lock LICENSE config/upstream.json config/oma-lite.json scripts/lemora.sh tests/Smoke.lean tests/MathlibSmoke.lean | tar -x -C "$root"
git -C "$tmp" show "$pin:.gitignore" > archive/lemora/gitignore
# Original CI files are historical because old branch conditions and artifacts do not carry over.
for f in wolfram-s-combinator.yml frontier14-large-finalize.yml frontier14-large-kernel.yml frontier14-large-pilot.yml publish-frontier14-pdf.yml papers.yml; do
  git -C "$tmp" show "$pin:.github/workflows/$f" > "archive/lemora/workflows/$f"
done
# Preserve distinct editorial versions without replacing the canonical final research tree.
for item in frontier14:06bf581f2bdf782b17e15bf19da7dec5dc14f62e tower:06d9ab37277922480954a3823aa9abb2a9e37997 batch05:350e4c91277aba787ae71e0697a683fa9bf87bdd batch06:fdb878d08ece73b76301bdbb11bdcbc6d6c2fc6f; do
  label="${item%%:*}"; rev="${item#*:}"
  mkdir -p "archive/lemora/editorial/$label"
  while IFS= read -r path; do
    if ! git -C "$tmp" cat-file -e "$pin:$path" 2>/dev/null || [[ "$(git -C "$tmp" rev-parse "$rev:$path")" != "$(git -C "$tmp" rev-parse "$pin:$path")" ]]; then
      git -C "$tmp" show "$rev:$path" > "archive/lemora/editorial/$label/${path##*/}"
    fi
  done < <(git -C "$tmp" ls-tree -r --name-only "$rev" -- "$prefix/paper")
done
# Preserve S-specific source state and contribution sections, not unrelated problem records.
git -C "$tmp" show "$pin:STATE.md" | awk 'function flush(){if (block ~ /Campaign 4 Wolfram active|W2-[A-Z]|Frontier14|Frontier 14|Wolfram-S|Wolfram S|B06|A00\/A01|A02|A03|B02|B03|B04|B05/) printf "%s",block; block=""} /^#{1,3} /{flush()} {block=block $0 "\n"} END{flush()}' > archive/lemora/STATE-wolfram.md
git -C "$tmp" show "$pin:research/CONTRIBUTIONS.md" | awk 'function flush(){if(block ~ /Wolfram|W2-[A-Z]|B06|Frontier14|A01|A02|B02|B03|B04|B05/)printf "%s",block; block=""} /^#{1,3} /{flush()} {block=block $0 "\n"} END{flush()}' > archive/lemora/CONTRIBUTIONS-wolfram.md
git -C "$tmp" show "$pin:AGENTS.md" > archive/lemora/AGENTS-historical.md
git -C "$tmp" show "$pin:research/RESEARCH_POLICY.md" > archive/lemora/RESEARCH_POLICY-historical.md
git -C "$tmp" ls-tree -r "$pin:$prefix" > archive/lemora/source-tree.tsv
printf '# Import receipt\n\nSource commit: %s\n\nSource and destination research tree: %s\n\nTracked research files: %s\n\nExact tree hash matched. Supporting files imported from the same pin; editorial variants archived. Original history remains in Lemora; relevant subtree history imported with rewritten commit IDs. This is content verification, not a fresh Rust/Lean build.\n' "$pin" "$actual" "$count" > archive/lemora/IMPORT_RECEIPT.md
git add -- flake.nix flake.lock LICENSE config scripts/lemora.sh tests archive/lemora
git commit -m "Preserve pinned tooling, editorial variants and import provenance"
[[ "$(git rev-parse "HEAD:$prefix")" == "$expected" ]]
git status --short
echo "Import verified: $actual ($count files). Push main without force."

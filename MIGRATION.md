# Migration and provenance

Pinned source: https://github.com/sguzman/lemora/tree/c2c1347a4e48f2b2ec927b996bb862bfc9762360
Source directory: problems/wolfram-s-combinator
Exact source subtree: b7b99384fb1f586b6c623eb526b2bbd6134540d1
Expected 318 tracked blobs, 11,191,473 bytes (including binary PDFs).
Source branch research/frontier14-proof-resume; latest commit timestamp 2026-12-06 17:49:45 UTC.

Migration uses a Git subtree split of only the research directory, then adds it under the original path. This preserves the relevant history with rewritten commit IDs; the original exact commit identities remain in Lemora and this provenance record. We do not merge the unrelated Lemora project history. Supporting pinned Nix/config/scripts/tests and historical Wolfram workflows are copied; historic workflows archived, not automatically activated. Editorial variants from separate branches are preserved in archive/lemora/editorial. Original mixed-project state/contribution ledgers remain in Lemora; S-specific excerpts and source URLs are preserved. Source repo unchanged.

Status: **complete, content verified**. [Successful import workflow](https://github.com/sguzman/stellix/actions/runs/47682871378), destination commit `6ba3ac428b22883dffd7b87fd4d57b9ff758a6d6`. Independently inspected the remote destination tree: exact source hash and 318 tracked files match. See [import receipt](archive/lemora/IMPORT_RECEIPT.md). Six additional historical proof files from alternate branches were imported and hash-verified; see [variant provenance](archive/lemora/proof-variants/PROVENANCE.json). The importer verifies the imported directory tree hash byte-for-byte against the pinned source, including PDFs and modes; this is not a mathematical proof replay. No clean local Rust/Lean/LaTeX bootstrap claimed yet.

Historical importer (already succeeded; do not rerun for ordinary setup): `bash scripts/import-lemora.sh`. Optional argument is the absolute path to an existing Lemora Git checkout, avoiding an extra download. No force push. If a partial import exists, inspect and resume only if exact pinned tree matches; never overwrite later research.

Original history and alternate branches remain accessible at Lemora; historical CI artifacts may expire, and ignored local caches/logs are not part of tracked import. No independent verification or prize acceptance claimed.

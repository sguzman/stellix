# Frontier14 editorial preparation — 2026-12-02

Authorized by math-papers owner decision; baseline 423f72506616a8fc3cff4de99e2c99d69003ce14. Dedicated editorial branch, no modification to active universality branch. No Frontier15 or external submission.

## Fresh repository-data identity check

Parsed the 183 original Rust Debug trees in FRONTIER14_UNKNOWN.txt, replaced the recorded zero-based preorder origin with H, checked 14 leaves in each, and compared exact canonical terms against the committed MATCH rows and ledger records. All three sets contain 183 distinct terms and coincide. This is a fresh identity/accounting check, not a Lean kernel replay. Ledger first-hit sum 183; final 6317434 + 372773 + 183 = 6690390.

## Replay boundary

Read direct, mapped and suffix47 sharded scripts. They require a prepared .workspace/formal-conjectures checkout and Frontier14Core.olean, plus historical source at 6489f3b80af33eba988dd21340622d78145f78c6. Direct targets 0–43 and mapped prefix/suffix targets use content-keyed caches. Suffix47 splits 38 rows; several machine root families require similarly sharded compilation. Historical README records interrupted monolithic attempts exceeding 20 GiB and others reaching 35 GiB; do not treat those as proof evidence. Independent replay must start from pinned clean outputs rather than accepting cached logs. Exact build orchestration, full target-to-final-theorem/axiom report and census provenance remain outstanding. Historical audit reports 183 verified protections; this session has not rerun Lean.

Manuscript attribution, AI disclosure and CC BY intent prepared; tracked baseline PDF is stale relative to this revision. Fresh PDF, literature comparison, contributor and rights clearance, clean proof replay remain gates.

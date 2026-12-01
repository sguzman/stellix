# Local Frontier 14 proof shards

## Target crosswalk audit

The deterministic matcher parses all 183 exact inputs in
`FRONTIER14_UNKNOWN.txt` and scans exact `Template` declarations in the
Wolfram dossier and shared Formal Conjectures cache, including historical
direct-batch source at commit `6489f3b80af33eba988dd21340622d78145f78c6`.
All 183 distinct trees now have exact source mappings. The audited protection
theorems map to distinct target trees: 170 are locally verified, with 13
historical direct-batch targets still open. The source, full TSV, and current
machine-readable counts are `frontier14-crosswalk.rs`,
`FRONTIER14_INPUT_CROSSWALK.tsv.txt`, and
`FRONTIER14_INPUT_CROSSWALK_AUDIT.json`. A source mapping is not itself a
verified protection theorem.

## Suffix47 mapped residual

Verified locally on 2026-12-01 under pinned Lean 4.33.1. Its 38 first-state
rows separately prove the seven row-indexed observation fields, which are
assembled with `fin_cases` into generic fields. The exact final certificate
and protection report `[propext, Classical.choice, Quot.sound]`; the entry
theorem is axiom-free. The assembler imports the existing exact predecessor
lemma and checks the final theorem audit. All 38 row modules and the final
modules are content-keyed in the shared Formal Conjectures checkout. Reproduce
with `compile-frontier14-suffix47-sharded.sh` inside `nix develop`.

## Historical direct residuals

Locally verified exact protections `f14Direct6`, `8`, `9`, `10`, `21`, `22`,
`23`, `25`, `31`, and `34` from the pinned historical source commit. Each
certificate and protection reports only `[propext]`; no `sorryAx`,
`Lean.ofReduceBool`, `trustCompiler`, or Lean errors appeared. The verifier
checks exact source and module fingerprints before reusing a cached `.olean`.
Run one target at a time, for example
`nix develop -c bash problems/wolfram-s-combinator/kernel-batches/local-shards/compile-frontier14-direct.sh f14Direct21`.
There are 13 direct targets remaining; see `STATE.md` and the audit JSON.

## Machine13 Case 91

Verified locally on 2026-11-30 UTC using the 38-state
`f14BacklogMachine13` certificate. Thirty-eight fixed-first-state root rows
compiled with individual axiom audits and were assembled into the generic
root theorem. The final certificate and protection theorem report only
`[propext, Classical.choice, Quot.sound]`; the exact entry lemma is axiom-free.
No forbidden axiom or Lean error appeared. This raises the individual
protection count from 149/183 to 150/183. Exact generated source and audit
are `Frontier14Machine13Case91.lean.txt` and
`FRONTIER14_LOCAL_MACHINE13_CASE91_AUDIT.json`. Row and final module source,
olean, log, and content keys remain cached in `.workspace/formal-conjectures`.
No CI or remote push was run.

## Machine10 Case 88

Verified locally on 2026-11-30 UTC using the 40-state
`f14BacklogMachine10` certificate. Forty fixed-first-state root rows compiled
with individual axiom audits and were assembled into the generic root
theorem. The final certificate and protection theorem report only
`[propext, Classical.choice, Quot.sound]`; the exact entry lemma is axiom-free.
No forbidden axiom or Lean error appeared. This raises the individual
protection count from 148/183 to 149/183. Exact generated source and audit
are `Frontier14Machine10Case88.lean.txt` and
`FRONTIER14_LOCAL_MACHINE10_CASE88_AUDIT.json`. Row and final module source,
olean, log, and content keys remain cached in `.workspace/formal-conjectures`.
No CI or remote push was run.

## Machine14 cases 94 and 95

Verified locally on 2026-11-30 UTC using the 40-state
`f14BacklogMachine14` certificate. Forty fixed-first-state root rows compiled
with individual axiom audits and were assembled into the generic root
theorem. The final certificate and both protection theorems report only
`[propext, Classical.choice, Quot.sound]`; both exact entry lemmas are
axiom-free. No forbidden axiom or Lean error appeared. This raises the
individual protection count from 146/183 to 148/183. Exact generated source
and audit are `Frontier14Machine14Cases94And95.lean.txt` and
`FRONTIER14_LOCAL_MACHINE14_CASES_AUDIT.json`. The row and final module source,
olean, log, and content keys remain cached in `.workspace/formal-conjectures`.
No CI or remote push was run.

These shards split one ternary finite certificate obligation by its first
argument. The fixed row has only `49^2 = 2,401` cases instead of one
`49^3 = 117,649` case proof. The row modules import the already cached
`Frontier14Core.olean` indirectly through `Frontier14Machine11.olean`.

From the pinned `formal-conjectures` checkout, run
`compile-machine11-root-row.sh N` for `0 <= N < 49`. The script saves each
source, log, and `.olean` beside the existing checkout artifacts and skips a
matching completed shard. Then run `assemble-machine11-root.sh` to audit all
49 cached rows and compile their generic root-field theorem. Run
`compile-machine11-case89.sh` afterward to check the other machine-11
certificate fields and the exact case-89 protection theorem. These helper
scripts use content fingerprints and skip matching successful results.

Measured rows stayed below 12 GiB sampled RSS. The work was split across two
disjoint serial batches (one Lean process in each); the maximum observed pair
was about 19.1 GiB combined. The assembled root theorem took under a minute;
the case-89 certificate/protection module sampled about 13.2 GiB RSS.

Pilot evidence on 2026-11-30 UTC:

- Correctly generated row lemmas `Frontier14Root0` through
  `Frontier14Root8` compiled. Each axiom audit reported only `propext`,
  `Classical.choice`, and `Quot.sound`.
- The first generator draft substituted the row for the fixed initial state
  rather than the quantified first argument. Its row-1 and row-2 outputs were
  invalid as certificate evidence; the corrected script uses cache key v2.
- These are root-field row lemmas only. They add no residual protection
  theorem to the audited 117/183 count.
- The exact generated `.lean`, `.olean`, `.log`, and `.cache-key` files are
  cached in the local `.workspace/formal-conjectures` checkout. A follow-up
  invocation returned `CACHED Frontier14Root1` without recompiling. Rows
  3–8 took 33–40 seconds each; sampled peak RSS ranged from 8.1 to 11.3 GiB.
- Rows 9–48 all compiled and passed an exact axiom-log check. The assembled
  generic root theorem passed with `[propext, Classical.choice, Quot.sound]`.
- The isolated machine-11 certificate, case-89 entry, and exact
  `f14BacklogCase89_protected` theorem compiled. Their axiom audits were
  respectively `[propext, Classical.choice, Quot.sound]`, no axioms, and
  `[propext, Classical.choice, Quot.sound]`. This raises the individual
  protection count by one, from 117/183 to 118/183.
- Durable source and audit record: `Frontier14Machine11Case89.lean.txt` and
  `FRONTIER14_LOCAL_CASE89_AUDIT.json` in this directory. Generated `.olean`
  and row caches remain in the shared `.workspace/formal-conjectures` tree.

This proves one of the remaining protection theorems. The shared-117 source
accounts for 32 of the other 65 outstanding theorems; the remaining 33 still
need an exact source mapping. Other machines and fields have not yet been
compiled with this decomposition.

## Operand64 follow-up

The first direct compile of the complete 44-state Operand64 certificate grew
past the 20 GiB per-process cap and was interrupted without a proof result. Do
not count it. The cached workflow now extracts the exact machine data from the
tracked `Frontier14OperandDraft.lean.txt`, proves root-field rows 0–43 with
`compile-operand64-root-row.sh`, assembles them with
`assemble-operand64-root.sh`, and then uses `compile-operand64.sh` for the
remaining certificate fields and exact protection theorem. Each successful
row is content-keyed and reused on resume.

Verified result on 2026-11-30 UTC: all 44 Operand64 root rows compiled from the
prepared data module and passed exact axiom audits. Their aggregate root
theorem compiled with `[propext, Classical.choice, Quot.sound]`. The isolated
certificate, reflexive entry theorem, and exact `f14Operand64_protected`
theorem then compiled; their audits were respectively the same three standard
axioms, no axioms, and the same three standard axioms. The protection count
increased from 118/183 to 119/183. Peak sampled RSS was at most 10.5 GiB per
row and about 11.3 GiB for the final certificate. No forbidden axiom or Lean
error appeared. The generated exact source is
`Frontier14Operand64Protection.lean.txt`, and the machine-readable audit is
`FRONTIER14_LOCAL_OPERAND64_AUDIT.json`; build outputs and all row caches stay
in `.workspace/formal-conjectures`.

The first wrapper draft accidentally included data declarations already
imported by the root module. That compile failed with duplicate-declaration
errors and produced no `.olean`; it is excluded from the evidence. The wrapper
now extracts only the certificate and theorem section, and the successful
compile above used that corrected source. The root assembler also had escaped
row interpolation in its first draft; correcting it allowed the cache audit
and aggregate compile to pass. Both fixes are in the local worktree and need
to be committed with this milestone.

## Operand65 follow-up

Verified result on 2026-11-30 UTC: all 35 fixed-first-state root rows compiled
and passed their exact axiom-log checks. Each row's source, `.olean`, log, and
content key is cached in `.workspace/formal-conjectures`; the aggregate root
module compiled with `[propext, Classical.choice, Quot.sound]`. The isolated
certificate, entry theorem, and exact `f14Operand65_protected` theorem also
compiled. Their audits report those same three standard axioms, no axioms,
and those same three standard axioms, respectively. No forbidden axiom or
Lean error appears. Exact generated theorem source and the machine-readable
audit are `Frontier14Operand65Protection.lean.txt` and
`FRONTIER14_LOCAL_OPERAND65_AUDIT.json` in this directory.

This raises the individual protection count from 119/183 to 120/183, leaving
63. The exact target-to-proof crosswalk is being reconciled against the
individual theorem audit; manifest membership alone is not counted as a
verified proof. No CI or remote push was run. The cached exact
source/olean/log/key for the final module remain in
`.workspace/formal-conjectures`.

## Machine8 cases 76 and 101

Verified locally on 2026-11-30 UTC using the 12-state `f14BacklogMachine8`
certificate. One isolated module compiled both exact protection theorems,
their entry paths, and the shared predecessor lemma. The certificate audit
uses `[propext]`; the predecessor lemma and both protections use
`[propext, Classical.choice, Quot.sound]`; both entry lemmas are axiom-free.
No forbidden axiom or Lean error appears. This raises the total from 120/183
to 122/183. The exact source and audit record are
`Frontier14Machine8Cases76And101.lean.txt` and
`FRONTIER14_LOCAL_MACHINE8_CASES_AUDIT.json`; the successful `.olean`, log,
and content key stay in the shared cache.

## Machine4 cases

Verified locally on 2026-11-30 UTC: the 22-state `f14BacklogMachine4`
certificate and all fourteen exact protections listed in
`FRONTIER14_LOCAL_MACHINE4_CASES_AUDIT.json` compiled in one isolated module.
All fourteen entry theorems are axiom-free. The machine certificate reports
`[propext]`; the predecessor lemma and each protection report
`[propext, Classical.choice, Quot.sound]`. No forbidden axiom or Lean error
appears. This moves the count from 122/183 to 136/183. Sampled Lean RSS was
11,459,916 KiB. Exact source is `Frontier14Machine4Cases.lean.txt`; the
successful `.olean`, log, and content key remain cached in
`.workspace/formal-conjectures`.

The first isolated compile failed because `permanently_protected_predecessor`
is defined in Lemora's `Foundation.lean`, not in the imported upstream core.
That failed compile produced no `.olean` and is not proof evidence. The
corrected source includes the exact supporting confluence proof from
`Foundation.lean`, fingerprints that file in its cache key, and prints the
predecessor lemma's axiom set before checking both residuals.

## Machine7 cases 15 and 77

Verified locally on 2026-11-30 UTC using the 23-state `f14BacklogMachine7`
certificate. One cached module compiled both exact entry paths and protection
theorems. The certificate reports `[propext]`; the predecessor lemma and both
protections report `[propext, Classical.choice, Quot.sound]`; both entries
are axiom-free. No forbidden axiom or Lean error appears. The count is now
138/183, leaving 45. The exact crosswalk has 12 mapped targets remaining and
33 residuals still lacking an exact Lean mapping. Exact source, audit, and
compiler are `Frontier14Machine7Cases15And77.lean.txt`,
`FRONTIER14_LOCAL_MACHINE7_CASES_AUDIT.json`, and
`compile-machine7-cases15-77.sh`. The successful `.olean`, log, and content
key remain cached in `.workspace/formal-conjectures`. No CI or remote push
was run.

## Machine9 cases 87 and 93

Verified locally on 2026-11-30 UTC using the 40-state `f14BacklogMachine9`
certificate. A monolithic attempt reached 35.5 GiB RSS and was interrupted
without producing an `.olean`; it is excluded from evidence. The exact
certificate root was then split into 40 fixed-first-state rows. Each row
compiled and passed its axiom check, and the assembled generic root theorem
reports `[propext, Classical.choice, Quot.sound]`. The final certificate,
both axiom-free entry paths, and both exact protection theorems then compiled;
the certificate and protections use only those same three standard axioms.
No forbidden axiom or Lean error appears. This raises the total from 138/183
to 140/183, leaving 43. `prepare-machine9-data.sh`,
`compile-machine9-root-row.sh`, and `assemble-machine9-root.sh` preserve the
data, 40 row modules, and generic root theorem in the shared cache.
`compile-machine9-cases87-93.sh` reuses that theorem. Exact generated source
and audit are `Frontier14Machine9Cases87And93.lean.txt` and
`FRONTIER14_LOCAL_MACHINE9_CASES_AUDIT.json`. No CI or remote push was run.

## Machine12 cases 90 and 92

Verified locally on 2026-11-30 UTC using the 36-state `f14BacklogMachine12`
certificate. Its monolithic compile reached 34.5 GiB RSS and was interrupted
without producing an `.olean`; it is excluded from evidence. The root field
was split into 36 fixed-first-state rows, all compiled and axiom-audited, then
assembled into a generic root theorem. The final certificate, both axiom-free
entry paths, and exact protection theorems compiled; only
`[propext, Classical.choice, Quot.sound]` were reported. No forbidden axiom
or Lean error appears. The count moves from 140/183 to 142/183, leaving 41.
The preparation, row, assembly, and case compiler scripts, exact generated
Lean source, and audit are in this directory. All row and module outputs stay
cached under `.workspace/formal-conjectures`. No CI or remote push was run.

## Machine15 cases 96 through 99

Verified locally on 2026-11-30 UTC using the 38-state
`f14BacklogMachine15` certificate. Its 38 root rows were compiled and
axiom-audited independently, then assembled into a generic root theorem. The
final certificate, four axiom-free entry paths, and four exact protection
theorems compiled with only `[propext, Classical.choice, Quot.sound]`. No
forbidden axiom or Lean error appears. This moves the count from 142/183 to
146/183, leaving 37: four exact source-mapped targets and 33 residuals
without an exact Lean mapping. Preparation, row, assembly, and case compiler
scripts, exact generated source, and audit are recorded in this directory;
module artifacts remain cached in `.workspace/formal-conjectures`. No CI or
remote push was run.

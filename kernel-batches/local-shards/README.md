# Local Frontier 14 proof shards

These shards split one ternary finite certificate obligation by its first
argument. The fixed row has only `49^2 = 2,401` cases instead of one
`49^3 = 117,649` case proof. The tested row modules import the already cached
`Frontier14Core.olean` indirectly through `Frontier14Machine11.olean`.

From the pinned `formal-conjectures` checkout, run
`compile-machine11-root-row.sh N` for `0 <= N < 49`. The script saves each
source, log, and `.olean` beside the existing checkout artifacts and skips a
matching completed shard. Keep Lean compilation serial until peak memory is
measured across more rows. The certificate root theorem can later dispatch to
the row lemmas by cases on `x`.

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

This pilot does not yet establish that the other certificate fields, the
remaining machines, or the remaining 66 protection theorems fit the same
resource profile. In particular, the shared-117 source accounts for only 33
of those 66; the other 33 still need exact source mapping.

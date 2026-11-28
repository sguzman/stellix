# W2-C — Exact regular-event decision on the infinite Zachos orbit

2026-11-28 UTC. Restricted result for one explicit nonnormalizing seed, not general S universality or general regular-event decidability. Prior art: the recent public Forage409 formalization, pinned fd31dfb0f018e41fef08f6d5ddef6344a10d29b1, files formal_wolfram12/wolfram_12_benchmarks.lean and formal_wolfram_frontier/lo_jump_ahead_and_goe.lean, inspected source definitions and zachos_explicit_all_offsets / zachos_all_step_closed_form. Those source claims give the exact LO orbit in tower and context form. We independently derive the elementary recurrence below and its finite-automaton event algorithm; do not claim novelty of the orbit formula. No independent external kernel replay. The algorithm is not copied from that repository, and novelty of the automaton construction has not been established.

## 1. Unique infinite orbit

Use left-associated application. Let B=SS, A=SBB, T_0=A, T_(n+1)=B T_n. Each T_n is a normal form by induction: it has head S with exactly two arguments and both arguments are normal. The seed Z=A A has ten leaves. Define a one-hole context F_r(u)=S r u for a fixed normal tower r. It has no redex outside its hole. Start C_0 as the identity context. Define C_(n+1)=C_n composed with (F_(T_(n+1)))^(n+1), where composition means the earlier context remains outermost.

At checkpoint n the term is C_n(A T_n). Its only redex contracts to C_n(T_(n+1) T_(n+1)). Next, for j=0,...,n+1, the successive terms are
 C_n(F_(T_(n+1))^j(T_(n+1-j) T_(n+1))).
For j<n+1 the next step is forced by the root S rule T_(k+1) r = S S T_k r -> (S r)(T_k r) = F_r(T_k r). At j=n+1 the term is C_(n+1)(A T_(n+1)), the next checkpoint. All active applications have head spine three and normal arguments; every frozen context has head spine two and a normal sibling. Thus there is EXACTLY ONE redex at every stage, by induction on context depth. The orbit is infinite and covers all unrestricted descendants, not just a selected trace. Every step increases leaf count because the duplicated tower has at least five leaves. In particular the input is outside the finite-orbit case and detectors can have two infinite slices.

## 2. Finite macro-state construction

Fix any deterministic finite tree algebra (Q,s,d). Write b=d(s,s), a=d(d(s,b),b), q_n=eval(T_n), so q_0=a and q_(n+1)=d(b,q_n). Let f_r:Q->Q be f_r(v)=d(d(s,r),v), the evaluation of F_r. Let c_n:Q->Q be the automaton transformation induced by C_n. It obeys c_0=id, c_(n+1)=c_n composed with f_(q_(n+1))^(n+1).

For every r in Q maintain TWO finite arrays at macro n:
 P_n(r)=f_r^n as a function Q->Q;
 M_n(r)={ f_r^j(d(q_(n-j),r)) : 0<=j<=n } as a subset of Q.
Their recurrences have no unbounded counters:
 P_0(r)=id, P_(n+1)(r)=f_r composed with P_n(r);
 M_0(r)={d(a,r)}, M_(n+1)(r)={d(q_(n+1),r)} union f_r[M_n(r)].
The subset recurrence is exact by separating j=0 from j>=1 and substituting j-1.

The entire set of detector states visited in macro-cycle n, including its final checkpoint, is exactly
 { c_n(d(a,q_n)) } union c_n[M_(n+1)(q_(n+1))].
This follows directly by evaluating the unique orbit formula, not by merging possible concrete paths. All data for the next macro tuple (q_(n+1), c_(n+1), P_(n+1), M_(n+1)) and for its preceding cycle's visited states are computed from the current tuple.

There are finitely many tuples: for m=|Q|>=1 an upper bound is m * m^m * (m^m)^m * 2^(m²). Hence deterministic iteration of macro tuples eventually repeats. For any regular detector, check the visited state set against its accept set at each cycle; if a hit occurs answer yes, and if a tuple repeats without a hit answer no. This is a total mathematical decision algorithm; the implementation admits a finite resource budget and reports Budget rather than false on exhaustion. No bound on tree size or step count is used. It applies to all five ordinary evaluation orders and unrestricted existential event reachability on Z, because the reduction is unique. It does not follow that the orbit language itself is regular or that negative instances have regular inductive separators.

## 3. Evidence and remaining gap

The previous W2-B Rust verifier passed (job 141010266959); Lean and manuscript pending at inspection. Added an independent Rust finite macro-state solver, comparing exact visited state sets against concrete unique-redex trajectories for ten macro cycles, parity detector exclusion, and a positive size-threshold detector. Added six Lean supporting drafts for normal towers and two root identities; the complete uniqueness/orbit and automata algorithm proofs remain informal. No general separator completeness follows: exact event decidability for one orbit does not give an inductive regular language containing that orbit and excluding a detector. Next investigate whether the finite macro recurrence can be turned into actual regular inductive separators, or find a detector excluding a nonregular orbit for which every inductive regular superset necessarily contains an event. Distinguish this from regular separability without inductiveness. No full prize result, official credit, or novelty claim.

# W2-D — Regular backward-event languages on the tower configuration family

2026-11-28 UTC. Extends ZACHOS_EVENTS.md from one seed to an infinite regular forward-closed family. Independent construction based on the attributed tower recurrence; no novelty claim or general universality result.

## 1. A regular forward-closed domain

Use the same B=SS, A=SBB, T_0=A, T_(k+1)=B T_k. Define K by the grammar
  K ::= App(T,T) | App(App(S,T),K),
  T ::= A | App(B,T).
These are ordinary regular tree grammar productions with abbreviations for fixed finite terms. Equivalently every configuration is C(T_k T_l) for a context C made of any finite sequence of F_(T_r)(u)=S T_r u, with independently chosen tower indices. Parsing is unique: a tower has spine two, an active pair spine three, and a wrapper has spine two whose left subtree has spine one (S T_r); the active pair's left subtree instead has spine two. Tower indices themselves are unique from their leaf counts.

Every configuration has exactly one redex. At an active pair with k>0 its successor is F_(T_l)(T_(k-1) T_l); with k=0 it is T_(l+1) T_(l+1). Wrapper steps lift the unique hole step. This proves closure and nontermination for the entire family, not just the seed. No equality constraint on the two initial indices or on wrapper indices is required.

## 2. Exact future states for arbitrary configurations

Fix a finite deterministic algebra with states Q, leaf s, operation d. Retain q_k, P_k(r), M_k(r), f_r, and macro update of ZACHOS_EVENTS.md. The tower summary U_k=(q_k,P_k,M_k) evolves by a deterministic map on a finite set as k increases; U_0 is explicit. In particular it is a finite bottom-up summary of a tower term. No integer k needs to be retained by an automaton.

For T_k T_l, the countdown including its endpoint visits exactly the states M_k(q_l). Its endpoint is F_(T_l)^k(A T_l), so at that point the macro tuple is (q_l,P_k(q_l),P_l,M_l), with the second component the outer context map. Apply the previous macro transition from this tuple until a tuple repeats, collecting all visited states. The union of those states with M_k(q_l) is the EXACT set of all future algebra states of this active pair (including the initial term). Denote it V(U_k,U_l). It is a computable function on finite summary pairs, even when the detector never accepts. For a wrapper F_(T_r)(u), its exact future-state set is f_(q_r)[V(u)]: every rewrite lies in the hole and every hole step can be lifted. This identity holds for arbitrary nesting, independent of the tower indices of the surrounding contexts.

## 3. Regularity and separator theorem

A deterministic finite bottom-up automaton can carry simultaneously: flags for the finitely many fixed subterms of A and B; optional tower summary U; optional partial wrapper summary q for the shape App(S,T); optional configuration future-state set V subset Q. At each binary node, compute these from the child flags/summaries by the grammar above. For the fixed term A use U_0, for App(B,T) use the tower summary update, for an active pair use the finite table V(U_k,U_l), and for a wrapper take the image of the child's V under f_r. All these components range over finite sets. The shape alternatives are unambiguous as established in section 1. The finite V table is effectively computable using exhaustive macro-state repeat detection; no bounded concrete simulation or unbounded index is part of the resulting automaton.

For any regular event H with accepting states F, the language
  Safe_K(H)={t in K: no contextual descendant of t (including t itself) belongs to H}
is regular: accept precisely a defined configuration summary V with V intersect F empty. This is the exact relative backward-event complement, not just a size approximation. It is forward closed because K is forward closed and every descendant of a successor is a descendant of the original term. It excludes H by reflexivity. Thus EVERY negative regular-event instance with input in K admits an effectively constructible regular inductive separator. Dually the set of inputs in K with a reachable event is regular. This is stronger than decidability for each particular seed or even decidability on K; it supplies one finite recognizer for all safe inputs for a fixed detector.

It does not establish separator completeness for arbitrary S terms. It does not establish regularity of the exact descendant set of any seed. The proof uses the frozen context and unique active redex; general S rewriting can duplicate nonnormal subterms, activate multiple independent foci, and create new redexes across context boundaries. The finite summary recurrence is not justified for such terms.

## 4. Implementation and verification

The Rust reference evaluator parses the actual finite input and computes its exact future-state set via the same macro table computation on demand. It returns Outside for a nonconfiguration and Budget on resource exhaustion. It uses concrete tower indices only for parsing and initial summary computation; it does not explicitly materialize the potentially enormous complete bottom-up automaton, whose existence and effective construction are established above. Added four tests for configuration recognition, context image, exact future-set one-step identity, and seed consistency. The preceding W2-C Rust job 141010770050 failed at a closure parameter inference error (E0282 at line 440); explicitly typed both parameters in this commit. W2-B passed all 20 tests and 15 Lean declarations. Previous W2-C Lean and paper pending at inspection. Added three Lean drafts for uniqueness with normal arguments, K closure and existence of successor; automata theorem remains informal. No full prize solution, independent novelty assessment or official credit.

Next: seek additional forward-closed regular domains with effective exact future-state summaries, particularly products of independent tower configurations under frozen underapplied contexts. Then examine interacting redexes and the boundary where regularity fails; avoid repeating only the single-orbit result.

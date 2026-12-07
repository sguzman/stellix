use lemora_pure_s::symbolic::{
    compositional_protection, explore_normalization, f3_recurrence_algebra, node, normalizes,
    CertifiedClosure, HeadShieldProtection, SymbolicAlgebra, Template,
};
use lemora_pure_s::Automaton;
use std::collections::{HashMap, HashSet};

fn f3_seed() -> Template {
    let s = Template::S;
    let h = Template::Hole(0);
    let a = node(node(s.clone(), s.clone()), s.clone());
    let p = node(node(s.clone(), a), s.clone());
    let d = node(node(s.clone(), p), node(s.clone(), h));
    node(node(node(s.clone(), node(s.clone(), s.clone())), s), d)
}

/// Exact bottom-up state set of all closed pure-S trees.
fn pure_states(a: &lemora_pure_s::symbolic::SymbolicAlgebra) -> Vec<usize> {
    let n = a.algebra.accept.len();
    let mut known = vec![false; n];
    known[a.algebra.leaf] = true;
    loop {
        let previous = known.clone();
        for (l, &hl) in previous.iter().enumerate() {
            if !hl { continue; }
            for (r, &hr) in previous.iter().enumerate() {
                if hr { known[a.algebra.delta[l][r]] = true; }
            }
        }
        if known == previous { break; }
    }
    known.iter().enumerate().filter_map(|(q, &yes)| yes.then_some(q)).collect()
}

/// Exact state set obtained by placing the marked input in any pure-S
/// application context, saturated using every realized pure sibling state.
fn context_states(
    a: &lemora_pure_s::symbolic::SymbolicAlgebra,
    start: usize,
    pure: &[usize],
) -> Vec<usize> {
    let n = a.algebra.accept.len();
    let mut known = vec![false; n];
    known[start] = true;
    loop {
        let previous = known.clone();
        for (q, &hq) in previous.iter().enumerate() {
            if !hq { continue; }
            for &p in pure {
                known[a.algebra.delta[q][p]] = true;
                known[a.algebra.delta[p][q]] = true;
            }
        }
        if known == previous { break; }
    }
    known.iter().enumerate().filter_map(|(q, &yes)| yes.then_some(q)).collect()
}

fn pure_witnesses(a: &SymbolicAlgebra) -> Vec<Option<Template>> {
    let n = a.algebra.accept.len();
    let mut known = vec![None; n];
    known[a.algebra.leaf] = Some(Template::S);
    loop {
        let previous = known.clone();
        for (l, left) in previous.iter().enumerate() {
            let Some(left) = left else { continue };
            for (r, right) in previous.iter().enumerate() {
                let Some(right) = right else { continue };
                let q = a.algebra.delta[l][r];
                if known[q].is_none() {
                    known[q] = Some(node(left.clone(), right.clone()));
                }
            }
        }
        if known == previous { break; }
    }
    known
}

fn context_witnesses(
    a: &SymbolicAlgebra,
    start: usize,
    pure: &[Option<Template>],
) -> Vec<Option<Template>> {
    let mut known = vec![None; a.algebra.accept.len()];
    known[start] = Some(Template::Hole(0));
    loop {
        let previous = known.clone();
        for (q, context) in previous.iter().enumerate() {
            let Some(context) = context else { continue };
            for (p, term) in pure.iter().enumerate() {
                let Some(term) = term else { continue };
                let left = a.algebra.delta[q][p];
                let right = a.algebra.delta[p][q];
                if known[left].is_none() {
                    known[left] = Some(node(context.clone(), term.clone()));
                }
                if known[right].is_none() {
                    known[right] = Some(node(term.clone(), context.clone()));
                }
            }
        }
        if known == previous { break; }
    }
    known
}

fn plug(context: &Template, value: &Template) -> Template {
    match context {
        Template::S => Template::S,
        Template::Hole(_) => value.clone(),
        Template::App(l, r) => node(plug(l, value), plug(r, value)),
    }
}

fn pure_terms(leaves: usize) -> Vec<Template> {
    if leaves == 1 { return vec![Template::S]; }
    let mut out = Vec::new();
    for left_leaves in 1..leaves {
        for left in pure_terms(left_leaves) {
            for right in pure_terms(leaves - left_leaves) {
                out.push(node(left.clone(), right));
            }
        }
    }
    out
}

fn bounded_contexts(extra_s_leaves: usize) -> Vec<Template> {
    if extra_s_leaves == 0 { return vec![Template::Hole(0)]; }
    let mut out = Vec::new();
    for marked_s in 0..extra_s_leaves {
        let pure_s = extra_s_leaves - marked_s;
        for marked in bounded_contexts(marked_s) {
            for pure in pure_terms(pure_s) {
                out.push(node(marked.clone(), pure.clone()));
                out.push(node(pure, marked.clone()));
            }
        }
    }
    out
}

fn root_contract(t: &Template) -> Option<Template> {
    let Template::App(left, z) = t else { return None };
    let Template::App(left, y) = left.as_ref() else { return None };
    let Template::App(s, x) = left.as_ref() else { return None };
    if **s != Template::S { return None; }
    Some(node(node(x.as_ref().clone(), z.as_ref().clone()),
              node(y.as_ref().clone(), z.as_ref().clone())))
}

fn successors(t: &Template) -> Vec<Template> {
    let mut out = Vec::new();
    if let Some(root) = root_contract(t) { out.push(root); }
    if let Template::App(l, r) = t {
        out.extend(successors(l).into_iter().map(|u| node(u, r.as_ref().clone())));
        out.extend(successors(r).into_iter().map(|u| node(l.as_ref().clone(), u)));
    }
    out
}

/// Materialize the reachable synchronous product, retaining the F3 grammar
/// acceptance and requiring rejection by the supplied predecessor stage.
fn f3_stage_product(
    g: &SymbolicAlgebra,
    f: &SymbolicAlgebra,
) -> (SymbolicAlgebra, Vec<(usize, usize)>) {
    let mut states = vec![
        (g.algebra.leaf, f.algebra.leaf),
        (g.hole_states[0], f.hole_states[0]),
    ];
    let mut ids: HashMap<_, _> = states.iter().copied().enumerate().map(|(i, q)| (q, i)).collect();
    loop {
        let before = states.len();
        let snapshot = states.clone();
        for &(gl, fl) in &snapshot {
            for &(gr, fr) in &snapshot {
                let q = (g.algebra.delta[gl][gr], f.algebra.delta[fl][fr]);
                if !ids.contains_key(&q) {
                    let id = states.len();
                    ids.insert(q, id);
                    states.push(q);
                }
            }
        }
        if states.len() == before { break; }
    }
    let n = states.len();
    let delta: Vec<Vec<usize>> = states
        .iter()
        .map(|&(gl, fl)| {
            states
                .iter()
                .map(|&(gr, fr)| {
                    ids[&(g.algebra.delta[gl][gr], f.algebra.delta[fl][fr])]
                })
                .collect()
        })
        .collect();
    let accept = states
        .iter()
        .map(|&(gq, fq)| f.algebra.accept[fq] && !g.algebra.accept[gq])
        .collect();
    let leaf = ids[&(g.algebra.leaf, f.algebra.leaf)];
    let hole = ids[&(g.hole_states[0], f.hole_states[0])];
    assert_eq!(n, delta.len());
    (
        SymbolicAlgebra {
            algebra: Automaton { leaf, delta, accept },
            hole_states: vec![hole],
        },
        states,
    )
}

fn main() {
    let shield = HeadShieldProtection::new().expect("construct fixed G algebra");
    let g0 = shield
        .materialize(1, 300)
        .expect("materialize G0")
        .expect("G0 fits cap")
        .quotient()
        .expect("minimize G0");
    let g1 = g0
        .preimage(true, 20_000)
        .expect("compute G1")
        .expect("G1 fits cap")
        .quotient()
        .expect("minimize G1");
    let g2 = g1
        .preimage(true, 20_000)
        .expect("compute G2")
        .expect("G2 fits cap")
        .quotient()
        .expect("minimize G2");
    let f3 = f3_recurrence_algebra(1, 100)
        .expect("compute F3 recurrence algebra")
        .expect("F3 algebra fits cap")
        .quotient()
        .expect("minimize F3 algebra");
    let (f3g2, f3g2_components) = f3_stage_product(&g2, &f3);
    let contexts: HashSet<_> = (0..=7)
        .flat_map(bounded_contexts)
        .collect();

    println!(
        "states G0={} G1={} G2={} F3={} F3xG2={}",
        g0.algebra.accept.len(),
        g1.algebra.accept.len(),
        g2.algebra.accept.len(),
        f3.algebra.accept.len(),
        f3g2.algebra.accept.len()
    );
    assert_eq!(
        [g0.algebra.accept.len(), g1.algebra.accept.len(), g2.algebra.accept.len()],
        [26, 57, 166]
    );
    assert_eq!(f3.algebra.accept.len(), 23);
    assert_eq!(f3g2.algebra.accept.len(), 227);

    let mut wrapped = f3_seed();
    let pure0 = pure_states(&g0);
    let pure1 = pure_states(&g1);
    let pure2 = pure_states(&g2);
    let pure_f3g2 = pure_states(&f3g2);
    let pure_f3g2_witnesses = pure_witnesses(&f3g2);
    let product_is_invariant = f3g2.is_protection_invariant();
    println!("F3xG2_protection_invariant={product_is_invariant:?}");
    assert_eq!(product_is_invariant, Ok(true));
    let product_step_pairs = f3g2.step_pairs().expect("exact F3xG2 step relation");
    let g2_pairs = g2.step_pairs().expect("exact G2 contextual state pairs");
    let g2_sink_successors: Vec<_> = g2_pairs[3]
        .iter()
        .enumerate()
        .filter_map(|(q, &present)| (present && g2.algebra.accept[q]).then_some(q))
        .collect();
    println!("G2_state3_accepting_one_step_successors={g2_sink_successors:?}");
    assert_eq!(g2_sink_successors, [59, 70, 98, 134, 135]);
    for n in 1..=12 {
        wrapped = node(Template::S, wrapped);
        let mut report = Vec::new();
        for (stage, (algebra, pure)) in
            [(&g0, &pure0), (&g1, &pure1), (&g2, &pure2)]
                .into_iter()
                .enumerate()
        {
            let start = algebra.eval(&wrapped).expect("one-hole term evaluates");
            let states = context_states(algebra, start, pure);
            let accepted: Vec<_> = states
                .iter()
                .copied()
                .filter(|&q| algebra.algebra.accept[q])
                .collect();
            assert_eq!(start, 3);
            assert_eq!(states, [3]);
            assert!(accepted.is_empty());
            report.push((stage, start, states, accepted));
        }
        let product_start = f3g2.eval(&wrapped).expect("product term evaluates");
        let product_contexts = context_states(&f3g2, product_start, &pure_f3g2);
        let witnesses = context_witnesses(&f3g2, product_start, &pure_f3g2_witnesses);
        let product_bad: Vec<_> = product_contexts
            .iter()
            .copied()
            .filter(|&q| !f3g2.algebra.accept[q])
            .collect();
        let mut possible_g3_targets = Vec::new();
        for &source in &product_contexts {
            for (target, &present) in product_step_pairs[source].iter().enumerate() {
                if present && g2.algebra.accept[f3g2_components[target].0] {
                    possible_g3_targets.push((source, target));
                }
            }
        }
        let product_components: Vec<_> = product_contexts
            .iter()
            .map(|&q| (q, f3g2_components[q]))
            .collect();
        assert_eq!(
            product_components,
            [(4, (3, 3)), (168, (3, 16)), (197, (3, 20))]
        );
        assert_eq!(product_bad, [4]);
        assert_eq!(
            possible_g3_targets,
            [(4, 81), (4, 99), (4, 123), (4, 164), (4, 166)]
        );
        let unresolved_context = witnesses[4]
            .as_ref()
            .expect("state 4 is context-reachable");
        let unresolved_term = plug(unresolved_context, &wrapped);
        let concrete_g3_targets: Vec<_> = successors(&unresolved_term)
            .into_iter()
            .filter_map(|u| {
                let q = g2.eval(&u).expect("successor evaluates in G2");
                g2.algebra.accept[q].then_some(q)
            })
            .collect();
        let mut concrete_product_targets: Vec<_> = successors(&unresolved_term)
            .into_iter()
            .map(|u| f3g2.eval(&u).expect("successor evaluates in F3xG2"))
            .collect();
        concrete_product_targets.sort_unstable();
        concrete_product_targets.dedup();
        let summarized_product_targets: Vec<_> = f3g2
            .one_step_states(&unresolved_term)
            .expect("exact product one-step summary")
            .into_iter()
            .enumerate()
            .filter_map(|(q, present)| present.then_some(q))
            .collect();
        assert_eq!(concrete_product_targets, summarized_product_targets);
        let concrete_product_target_components: Vec<_> = concrete_product_targets
            .iter()
            .map(|&q| (q, f3g2_components[q], f3g2.algebra.accept[q]))
            .collect();
        let first_reducts = successors(&unresolved_term);
        let mut depth_two_terms = HashSet::new();
        let mut depth_two_states = HashSet::new();
        let mut depth_two_g2_accepting = HashSet::new();
        for first in &first_reducts {
            for second in successors(first) {
                let gq = g2.eval(&second).expect("two-step reduct evaluates in G2");
                let pq = f3g2
                    .eval(&second)
                    .expect("two-step reduct evaluates in F3xG2");
                depth_two_terms.insert(second);
                depth_two_states.insert(pq);
                if g2.algebra.accept[gq] {
                    depth_two_g2_accepting.insert(gq);
                }
            }
        }
        let depth_two_components: Vec<_> = depth_two_states
            .iter()
            .map(|&q| (q, f3g2_components[q], f3g2.algebra.accept[q]))
            .collect();
        let mut unresolved_context_count = 0;
        let mut bounded_context_g3_witnesses = Vec::new();
        for context in &contexts {
            let term = plug(context, &wrapped);
            if f3g2.eval(&term).expect("context product state") != 4 { continue; }
            unresolved_context_count += 1;
            for successor in successors(&term) {
                let q = g2.eval(&successor).expect("successor G2 state");
                if g2.algebra.accept[q] {
                    bounded_context_g3_witnesses.push((context.clone(), q));
                    break;
                }
            }
        }
        if n == 2 {
            println!(
                "n=2 shortest_unresolved_term={unresolved_term:?} concrete_product_one_step_targets={concrete_product_target_components:?}"
            );
            println!(
                "n=2 shortest_unresolved_first_reducts={} distinct_two_step_terms={} two_step_product_states={depth_two_components:?} two_step_G2_accepting={depth_two_g2_accepting:?}",
                first_reducts.len(),
                depth_two_terms.len()
            );
            let head_certificates: Vec<_> = first_reducts
                .iter()
                .map(|term| shield.head_predecessor(term, 64, 100_000))
                .collect();
            println!("n=2 first_reduct_head_certificates={head_certificates:?}");
            let erasure_sn = normalizes(&unresolved_term.erase());
            let complete_closure = explore_normalization(&unresolved_term, 20_000, 10_000)
                .expect("normalization-certified closure replay");
            match complete_closure {
                CertifiedClosure::Complete(terms) => {
                    let g2_accepting: Vec<_> = terms
                        .iter()
                        .filter_map(|term| {
                            let q = g2.eval(term).expect("closure term evaluates in G2");
                            g2.algebra.accept[q].then_some(q)
                        })
                        .collect();
                    println!(
                        "n=2 unresolved_erasure_SN={erasure_sn} complete_closure_terms={} G2_accepting_descendants={g2_accepting:?}",
                        terms.len()
                    );
                }
                CertifiedClosure::Unsafe(term) => println!(
                    "n=2 unresolved_erasure_SN={erasure_sn} closure_status=unsafe witness={term:?}"
                ),
                CertifiedClosure::ErasureDiverges => println!(
                    "n=2 unresolved_erasure_SN={erasure_sn} closure_status=erasure_diverges"
                ),
                CertifiedClosure::Budget => println!(
                    "n=2 unresolved_erasure_SN={erasure_sn} closure_status=budget"
                ),
            }
            let mut frontier = HashSet::from([unresolved_term.clone()]);
            for depth in 0..=128 {
                let mut pending = HashSet::new();
                let mut g2_witness = None;
                let mut protected = 0;
                let mut compositional_certified = 0;
                let mut normal_forms = 0;
                let mut unprotected = 0;
                let mut unsafe_witness = None;
                let mut g3_witness = None;
                let mut one_step_g2_sources = 0;
                let mut frontier_components = HashSet::new();
                for term in &frontier {
                    if !term.protected() {
                        unprotected += 1;
                        unsafe_witness = Some(term.clone());
                        break;
                    }
                    if compositional_protection(term) {
                        compositional_certified += 1;
                    }
                    let gq = g2.eval(term).expect("BFS term evaluates in G2");
                    if g2.algebra.accept[gq] {
                        g2_witness = Some(term.clone());
                        break;
                    }
                    let next = successors(term);
                    let mut direct_g2_targets: Vec<_> = next
                        .iter()
                        .map(|u| g2.eval(u).expect("one-step reduct evaluates in G2"))
                        .collect();
                    direct_g2_targets.sort_unstable();
                    direct_g2_targets.dedup();
                    let summarized_g2_targets: Vec<_> = g2
                        .one_step_states(term)
                        .expect("exact one-step G2 summary")
                        .into_iter()
                        .enumerate()
                        .filter_map(|(q, present)| present.then_some(q))
                        .collect();
                    assert_eq!(direct_g2_targets, summarized_g2_targets);
                    if let Some(target) = direct_g2_targets
                        .iter()
                        .copied()
                        .find(|&q| g2.algebra.accept[q])
                    {
                        one_step_g2_sources += 1;
                        g3_witness = Some((term.clone(), target));
                        break;
                    }
                    let pq = f3g2.eval(term).expect("BFS term evaluates in F3xG2");
                    frontier_components.insert(f3g2_components[pq]);
                    if f3g2.algebra.accept[pq] {
                        protected += 1;
                        continue;
                    }
                    if next.is_empty() {
                        normal_forms += 1;
                    } else {
                        pending.extend(next);
                    }
                }
                println!(
                    "n=2 unresolved_witness_BFS_depth={depth} frontier={} components={frontier_components:?} invariant_protected={protected} compositional_certified={compositional_certified} G3_sources={one_step_g2_sources} normal_forms={normal_forms} unresolved_successors={}",
                    frontier.len(),
                    pending.len()
                );
                if let Some(witness) = g2_witness {
                    println!("n=2 unresolved_witness_reaches_G2_at_depth={depth} witness={witness:?}");
                    break;
                }
                if let Some((witness, target)) = g3_witness {
                    println!(
                        "n=2 unresolved_witness_reaches_G2_at_depth={} via_target_state={target} witness={witness:?}",
                        depth + 1
                    );
                    break;
                }
                assert_eq!(one_step_g2_sources, 0);
                if let Some(witness) = unsafe_witness {
                    println!("n=2 unresolved_witness_exposes_hole_at_depth={depth} witness={witness:?}");
                    break;
                }
                assert_eq!(frontier_components, HashSet::from([(3, 3)]));
                assert_eq!(protected, 0);
                assert_eq!(compositional_certified, 0);
                assert_eq!(normal_forms, 0);
                assert_eq!(unprotected, 0);
                assert_eq!(frontier.len(), 1 + depth * (depth + 1) / 2);
                if pending.is_empty() {
                    println!("n=2 unresolved_witness_all_branches_closed_safe_at_depth={depth}");
                    break;
                }
                if pending.len() > 50_000 {
                    println!("n=2 unresolved_witness_BFS_cap_hit={}", pending.len());
                    break;
                }
                frontier = pending;
            }
        }
        assert_eq!(unresolved_context_count, 3538);
        assert!(bounded_context_g3_witnesses.is_empty());
        println!("n={n} exact_unbounded_context_state_sets={report:?} F3xG2_context_states={product_components:?} outside_separator={product_bad:?} abstract_G3_pairs={possible_g3_targets:?} shortest_unresolved_context={unresolved_context:?} concrete_G3_target_states={concrete_g3_targets:?} bounded_S_leaves_7_unresolved_contexts={unresolved_context_count} bounded_G3_witnesses={bounded_context_g3_witnesses:?}");
    }
}

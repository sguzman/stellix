use lemora_pure_s::symbolic::{node, HeadShieldProtection, Template};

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

    println!(
        "states G0={} G1={} G2={}",
        g0.algebra.accept.len(),
        g1.algebra.accept.len(),
        g2.algebra.accept.len()
    );
    assert_eq!(
        [g0.algebra.accept.len(), g1.algebra.accept.len(), g2.algebra.accept.len()],
        [26, 57, 166]
    );

    let mut wrapped = f3_seed();
    let pure0 = pure_states(&g0);
    let pure1 = pure_states(&g1);
    let pure2 = pure_states(&g2);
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
        println!("n={n} exact_unbounded_context_state_sets={report:?}");
    }
}

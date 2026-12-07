use lemora_pure_s::symbolic::{
    f3_recurrence_algebra, node, HeadShieldProtection, SymbolicAlgebra, Template,
};
use lemora_pure_s::Automaton;
use std::collections::{HashMap, VecDeque};

const SUMMARY_CAP: usize = 100_000;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Head {
    S0,
    S1(usize),
    S2(usize, usize),
    Other,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Summary {
    state: usize,
    head: Head,
    one_step_targets: Vec<u64>,
}

fn empty_targets(states: usize) -> Vec<u64> {
    vec![0; states.div_ceil(64)]
}

fn insert_target(targets: &mut [u64], state: usize) {
    targets[state / 64] |= 1u64 << (state % 64);
}

fn target_states(targets: &[u64], states: usize) -> Vec<usize> {
    (0..states)
        .filter(|&q| targets[q / 64] & (1u64 << (q % 64)) != 0)
        .collect()
}

fn summarize(a: &SymbolicAlgebra, t: &Template) -> Summary {
    let n = a.algebra.accept.len();
    match t {
        Template::S => Summary {
            state: a.algebra.leaf,
            head: Head::S0,
            one_step_targets: empty_targets(n),
        },
        Template::Hole(i) => Summary {
            state: a.hole_states[*i],
            head: Head::Other,
            one_step_targets: empty_targets(n),
        },
        Template::App(l, r) => {
            let left = summarize(a, l);
            let right = summarize(a, r);
            combine(a, &left, &right)
        }
    }
}

/// Exact summary of a term: its G2 state, its root S-spine descriptor, and
/// every G2 state obtained by one contextual contraction anywhere in it.
fn combine(a: &SymbolicAlgebra, l: &Summary, r: &Summary) -> Summary {
    let d = &a.algebra.delta;
    let n = a.algebra.accept.len();
    let state = d[l.state][r.state];
    let mut one_step_targets = empty_targets(n);
    for q in target_states(&l.one_step_targets, n) {
        insert_target(&mut one_step_targets, d[q][r.state]);
    }
    for q in target_states(&r.one_step_targets, n) {
        insert_target(&mut one_step_targets, d[l.state][q]);
    }

    let head = match l.head {
        Head::S0 => Head::S1(r.state),
        Head::S1(x) => Head::S2(x, r.state),
        Head::S2(x, y) => {
            let xz = d[x][r.state];
            let yz = d[y][r.state];
            insert_target(&mut one_step_targets, d[xz][yz]);
            Head::Other
        }
        Head::Other => Head::Other,
    };
    Summary { state, head, one_step_targets }
}

fn f3_seed() -> Template {
    let s = Template::S;
    let h = Template::Hole(0);
    let a = node(node(s.clone(), s.clone()), s.clone());
    let p = node(node(s.clone(), a), s.clone());
    let d = node(node(s.clone(), p), node(s.clone(), h));
    node(node(node(s.clone(), node(s.clone(), s.clone())), s), d)
}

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
    let delta = states
        .iter()
        .map(|&(gl, fl)| {
            states
                .iter()
                .map(|&(gr, fr)| ids[&(g.algebra.delta[gl][gr], f.algebra.delta[fl][fr])])
                .collect()
        })
        .collect();
    let accept = states
        .iter()
        .map(|&(gq, fq)| f.algebra.accept[fq] && !g.algebra.accept[gq])
        .collect();
    let leaf = ids[&(g.algebra.leaf, f.algebra.leaf)];
    let hole = ids[&(g.hole_states[0], f.hole_states[0])];
    (
        SymbolicAlgebra { algebra: Automaton { leaf, delta, accept }, hole_states: vec![hole] },
        states,
    )
}

fn root_contract(t: &Template) -> Option<Template> {
    let Template::App(left, z) = t else { return None };
    let Template::App(left, y) = left.as_ref() else { return None };
    let Template::App(s, x) = left.as_ref() else { return None };
    if **s != Template::S { return None; }
    Some(node(
        node(x.as_ref().clone(), z.as_ref().clone()),
        node(y.as_ref().clone(), z.as_ref().clone()),
    ))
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

fn direct_targets(a: &SymbolicAlgebra, t: &Template) -> Vec<usize> {
    let mut out: Vec<_> = successors(t)
        .iter()
        .map(|u| a.eval(u).expect("one-step reduct evaluates"))
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

fn pure_summaries(a: &SymbolicAlgebra) -> HashMap<Summary, Template> {
    let seed = Template::S;
    let initial = summarize(a, &seed);
    let mut terms = HashMap::from([(initial, seed)]);
    loop {
        let before = terms.len();
        let snapshot: Vec<_> = terms
            .iter()
            .map(|(summary, term)| (summary.clone(), term.clone()))
            .collect();
        for (ls, lt) in &snapshot {
            for (rs, rt) in &snapshot {
                let summary = combine(a, ls, rs);
                terms.entry(summary).or_insert_with(|| node(lt.clone(), rt.clone()));
            }
        }
        if terms.len() == before { return terms; }
        assert!(terms.len() <= SUMMARY_CAP, "pure summary cap exceeded");
    }
}

fn context_summaries(
    a: &SymbolicAlgebra,
    seed: Template,
    pure: &HashMap<Summary, Template>,
) -> HashMap<Summary, Template> {
    let initial = summarize(a, &seed);
    let mut terms = HashMap::from([(initial.clone(), seed)]);
    let mut queue = VecDeque::from([initial]);
    let pure_terms: Vec<_> = pure
        .iter()
        .map(|(summary, term)| (summary.clone(), term.clone()))
        .collect();

    while let Some(context_summary) = queue.pop_front() {
        let context_term = terms[&context_summary].clone();
        for (pure_summary, pure_term) in &pure_terms {
            for (summary, term) in [
                (
                    combine(a, &context_summary, pure_summary),
                    node(context_term.clone(), pure_term.clone()),
                ),
                (
                    combine(a, pure_summary, &context_summary),
                    node(pure_term.clone(), context_term.clone()),
                ),
            ] {
                if !terms.contains_key(&summary) {
                    assert!(terms.len() < SUMMARY_CAP, "context summary cap exceeded");
                    terms.insert(summary.clone(), term);
                    queue.push_back(summary);
                }
            }
        }
    }
    terms
}

fn main() {
    let shield = HeadShieldProtection::new().expect("construct fixed G algebra");
    let g0 = shield
        .materialize(1, 300).expect("materialize G0").expect("G0 fits cap")
        .quotient().expect("minimize G0");
    let g1 = g0.preimage(true, 20_000).expect("compute G1").expect("G1 fits cap")
        .quotient().expect("minimize G1");
    let g2 = g1.preimage(true, 20_000).expect("compute G2").expect("G2 fits cap")
        .quotient().expect("minimize G2");
    assert_eq!(g2.algebra.accept.len(), 166);
    let f3 = f3_recurrence_algebra(1, 100)
        .expect("compute F3 recurrence algebra")
        .expect("F3 algebra fits cap")
        .quotient()
        .expect("minimize F3 recurrence algebra");
    let (f3g2, f3g2_states) = f3_stage_product(&g2, &f3);
    assert_eq!(f3g2.algebra.accept.len(), 227);
    assert_eq!(f3g2.is_protection_invariant(), Ok(true));
    let pure_product = pure_summaries(&f3g2);
    println!(
        "F3xG2_states={} invariant=true pure_product_summaries={}",
        f3g2.algebra.accept.len(),
        pure_product.len()
    );
    let pure = pure_summaries(&g2);
    println!("G2_states={} pure_summaries={}", g2.algebra.accept.len(), pure.len());

    let mut candidate = f3_seed();
    let mut previous_candidate_summary: Option<Summary> = None;
    let mut previous_context_keys: Option<std::collections::HashSet<Summary>> = None;
    for n in 1..=12 {
        candidate = node(Template::S, candidate);
        let candidate_summary = summarize(&g2, &candidate);
        if let Some(previous) = &previous_candidate_summary {
            assert_eq!(
                &candidate_summary,
                previous,
                "unary-wrapper summary should be a fixed point after n=1"
            );
        }
        previous_candidate_summary = Some(candidate_summary);
        let contexts = context_summaries(&g2, candidate.clone(), &pure);
        let context_keys: std::collections::HashSet<_> = contexts.keys().cloned().collect();
        if let Some(previous) = &previous_context_keys {
            assert_eq!(
                &context_keys,
                previous,
                "context-summary closure should be stable with the candidate summary"
            );
        }
        previous_context_keys = Some(context_keys);
        let mut one_step_witnesses = Vec::new();
        for (summary, term) in &contexts {
            let computed = target_states(&summary.one_step_targets, g2.algebra.accept.len());
            let direct = direct_targets(&g2, term);
            assert_eq!(computed, direct, "summary disagrees with direct successors");
            let accepted: Vec<_> = computed
                .into_iter()
                .filter(|&q| g2.algebra.accept[q])
                .collect();
            if !accepted.is_empty() {
                one_step_witnesses.push((term.clone(), accepted));
            }
        }
        println!(
            "n={n} candidate_summary_fixed=true context_summaries={} one_step_G2_witnesses={}",
            contexts.len(),
            one_step_witnesses.len()
        );
        let product_contexts = context_summaries(&f3g2, candidate.clone(), &pure_product);
        let mut outside_invariant = Vec::new();
        for (summary, term) in &product_contexts {
            let computed = target_states(&summary.one_step_targets, f3g2.algebra.accept.len());
            let direct = direct_targets(&f3g2, term);
            assert_eq!(computed, direct, "product summary disagrees with direct reducts");
            let outside: Vec<_> = computed
                .into_iter()
                .filter(|&q| !f3g2.algebra.accept[q])
                .collect();
            if !outside.is_empty() {
                outside_invariant.push((term.clone(), outside));
            }
        }
        println!(
            "n={n} product_context_summaries={} reducts_outside_F3xG2={}",
            product_contexts.len(),
            outside_invariant.len()
        );
        if let Some((term, targets)) = outside_invariant.first() {
            let components: Vec<_> = targets.iter().map(|&q| f3g2_states[q]).collect();
            println!("n={n} unresolved_term={term:?} outside_product_components={components:?}");
        }
        if let Some((term, targets)) = one_step_witnesses.first() {
            println!("n={n} witness={term:?} target_states={targets:?}");
        }
    }
}

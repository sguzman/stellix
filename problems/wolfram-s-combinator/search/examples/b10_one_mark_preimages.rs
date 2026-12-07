use lemora_pure_s::symbolic::HeadShieldProtection;
use lemora_pure_s::symbolic::{node, SymbolicAlgebra, Template};
use std::collections::{HashMap, HashSet, VecDeque};

fn hole_count(t: &Template) -> usize {
    match t {
        Template::S => 0,
        Template::Hole(_) => 1,
        Template::App(l, r) => hole_count(l) + hole_count(r),
    }
}

fn leaf_count(t: &Template) -> usize {
    match t {
        Template::S | Template::Hole(_) => 1,
        Template::App(l, r) => leaf_count(l) + leaf_count(r),
    }
}

fn root_contract(t: &Template) -> Option<Template> {
    let Template::App(left, z) = t else { return None };
    let Template::App(left, y) = left.as_ref() else { return None };
    let Template::App(s, x) = left.as_ref() else { return None };
    if **s != Template::S { return None; }
    Some(node(node(x.as_ref().clone(), z.as_ref().clone()),
              node(y.as_ref().clone(), z.as_ref().clone())))
}

fn is_one_step(source: &Template, target: &Template) -> bool {
    if root_contract(source).as_ref() == Some(target) { return true; }
    match (source, target) {
        (Template::App(sl, sr), Template::App(tl, tr)) =>
            (sr == tr && is_one_step(sl, tl)) ||
            (sl == tl && is_one_step(sr, tr)),
        _ => false,
    }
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

fn root_expansions(t: &Template) -> Vec<Template> {
    let Template::App(left, right) = t else { return Vec::new() };
    let (Template::App(a, z1), Template::App(b, z2)) = (left.as_ref(), right.as_ref()) else {
        return Vec::new();
    };
    if z1 != z2 { return Vec::new(); }
    vec![node(
        node(node(Template::S, a.as_ref().clone()), b.as_ref().clone()),
        z1.as_ref().clone(),
    )]
}

fn one_step_predecessors(t: &Template) -> Vec<Template> {
    let mut out = root_expansions(t);
    if let Template::App(left, right) = t {
        out.extend(
            one_step_predecessors(left)
                .into_iter()
                .map(|u| node(u, right.as_ref().clone())),
        );
        out.extend(
            one_step_predecessors(right)
                .into_iter()
                .map(|u| node(left.as_ref().clone(), u)),
        );
    }
    out
}

fn in_g3(g2: &SymbolicAlgebra, t: &Template) -> bool {
    let state = g2.eval(t).expect("term evaluates in G2");
    g2.algebra.accept[state]
        || successors(t).iter().any(|u| {
            let q = g2.eval(u).expect("one-step reduct evaluates in G2");
            g2.algebra.accept[q]
        })
}

fn in_g4(g2: &SymbolicAlgebra, t: &Template) -> bool {
    in_g3(g2, t) || successors(t).iter().any(|u| in_g3(g2, u))
}

fn path_to_accept(a: &SymbolicAlgebra, start: &Template, max_steps: usize) -> Option<Vec<Template>> {
    let mut seen = HashSet::from([start.clone()]);
    let mut queue = VecDeque::from([(start.clone(), vec![start.clone()])]);
    while let Some((t, path)) = queue.pop_front() {
        if a.algebra.accept[a.eval(&t).ok()?] { return Some(path); }
        if path.len() - 1 == max_steps { continue; }
        for u in successors(&t) {
            if seen.insert(u.clone()) {
                let mut next_path = path.clone();
                next_path.push(u.clone());
                queue.push_back((u, next_path));
            }
        }
    }
    None
}

fn insert_pair(
    a: &SymbolicAlgebra,
    pairs: &mut [Vec<Option<(Template, Template)>>],
    source: Template,
    target: Template,
    queue: &mut VecDeque<(usize, usize)>,
) {
    let x = a.eval(&source).expect("source uses the single-hole alphabet");
    let y = a.eval(&target).expect("target uses the single-hole alphabet");
    if pairs[x][y].is_none() {
        pairs[x][y] = Some((source, target));
        queue.push_back((x, y));
    }
}

fn lift_boundary_by_fixed_context(
    g0: &SymbolicAlgebra,
    g2: &SymbolicAlgebra,
    source: Template,
    target: Template,
    left_wrap: bool,
) {
    let mut source = source;
    let mut target = target;
    let mut first_seen = HashMap::new();
    let mut index = 0usize;
    loop {
        assert!(is_one_step(&source, &target));
        let source_state = g2.eval(&source).expect("source evaluates in G2");
        let target_state = g2.eval(&target).expect("target evaluates in G2");
        let pair = (source_state, target_state);
        if let Some(&cycle_start) = first_seen.get(&pair) {
            println!(
                "boundary_context={} pair_cycle_start={} pair_cycle_period={} pair={pair:?} source_G2_accept={} target_G2_accept={}",
                if left_wrap { "S[.]" } else { "[.]S" },
                cycle_start,
                index - cycle_start,
                g2.algebra.accept[source_state],
                g2.algebra.accept[target_state]
            );
            if !g2.algebra.accept[source_state] && g2.algebra.accept[target_state] {
                let path = path_to_accept(g0, &target, 2)
                    .expect("G2 target has a checked path to G0 within two steps");
                assert!(is_one_step(&source, &target));
                println!(
                    "boundary_context={} infinite_B_family=true first_checked_path_to_G0_steps={}",
                    if left_wrap { "S[.]" } else { "[.]S" },
                    path.len() - 1
                );
            } else {
                println!(
                    "boundary_context={} infinite_B_family=false",
                    if left_wrap { "S[.]" } else { "[.]S" }
                );
            }
            break;
        }
        first_seen.insert(pair, index);
        if index > 0 && !g2.algebra.accept[source_state] && g2.algebra.accept[target_state] {
            assert!(is_one_step(&source, &target));
            let path = path_to_accept(g0, &target, 2)
                .expect("G2 target has a checked path to G0 within two steps");
            assert!(path.len() <= 3);
        }
        source = if left_wrap {
            node(Template::S, source)
        } else {
            node(source, Template::S)
        };
        target = if left_wrap {
            node(Template::S, target)
        } else {
            node(target, Template::S)
        };
        index += 1;
    }
}

fn one_hole_crossing_witness(a: &SymbolicAlgebra) -> Option<(Template, Template)> {
    let n = a.algebra.accept.len();
    let mut pure = vec![None; n];
    pure[a.algebra.leaf] = Some(Template::S);
    loop {
        let known = pure.clone();
        let mut changed = false;
        for (i, l) in known.iter().enumerate() {
            let Some(l) = l else { continue };
            for (j, r) in known.iter().enumerate() {
                let Some(r) = r else { continue };
                let q = a.algebra.delta[i][j];
                if pure[q].is_none() {
                    pure[q] = Some(node(l.clone(), r.clone()));
                    changed = true;
                }
            }
        }
        if !changed { break; }
    }

    let mut one = vec![None; n];
    one[a.hole_states[0]] = Some(Template::Hole(0));
    loop {
        let known = one.clone();
        let mut changed = false;
        for (i, h) in known.iter().enumerate() {
            let Some(h) = h else { continue };
            for (j, p) in pure.iter().enumerate() {
                let Some(p) = p else { continue };
                for (q, t) in [
                    (a.algebra.delta[i][j], node(h.clone(), p.clone())),
                    (a.algebra.delta[j][i], node(p.clone(), h.clone())),
                ] {
                    if one[q].is_none() {
                        one[q] = Some(t);
                        changed = true;
                    }
                }
            }
        }
        if !changed { break; }
    }

    let mut args = Vec::new();
    args.extend(pure.iter().filter_map(|t| t.clone().map(|t| (0, t))));
    args.extend(one.iter().filter_map(|t| t.clone().map(|t| (1, t))));
    let mut pairs = vec![vec![None; n]; n];
    let mut queue = VecDeque::new();

    for (hx, tx) in &args {
        for (hy, ty) in &args {
            for (hz, tz) in &args {
                if hx + hy + hz != 1 { continue; }
                let source = node(node(node(Template::S, tx.clone()), ty.clone()), tz.clone());
                let target = node(node(tx.clone(), tz.clone()), node(ty.clone(), tz.clone()));
                insert_pair(a, &mut pairs, source, target, &mut queue);
            }
        }
    }

    while let Some((x, y)) = queue.pop_front() {
        let (source, target) = pairs[x][y].as_ref().expect("queued pair has witness").clone();
        if !a.algebra.accept[x] && a.algebra.accept[y] { return Some((source, target)); }
        for sibling in pure.iter().filter_map(Option::as_ref) {
            insert_pair(a, &mut pairs, node(source.clone(), sibling.clone()), node(target.clone(), sibling.clone()), &mut queue);
            insert_pair(a, &mut pairs, node(sibling.clone(), source.clone()), node(sibling.clone(), target.clone()), &mut queue);
        }
    }
    None
}

fn main() {
    let cap = 20_000;
    let shield = HeadShieldProtection::new().expect("construct fixed G algebra");
    let initial = shield
        .materialize(1, 300)
        .expect("materialize fixed G algebra")
        .expect("initial materialization fits cap")
        .quotient()
        .expect("minimize initial algebra");

    let g0 = initial.clone();
    let mut current = initial;
    println!(
        "G0_states={} G0_hole_states={:?}",
        current.algebra.accept.len(), current.hole_states
    );

    for stage in 1..=4 {
        let crossings = current
            .backward_crossings()
            .expect("exact contextual relation");
        match current.preimage(true, cap).expect("exact preimage") {
            None => {
                println!("G{stage}_closure=cap:{cap} previous_crossings={crossings}");
                match current.compressed_reflexive_preimage(cap).expect("compressed exact preimage") {
                    Some(compressed) => {
                        let summaries = compressed.algebra.accept.len();
                        let minimized = compressed.quotient().expect("minimize compressed preimage");
                        println!("G{stage}_compressed_summaries={summaries} G{stage}_compressed_minimum_states={} G{stage}_compressed_backward_crossings={}",
                            minimized.algebra.accept.len(),
                            minimized.backward_crossings().expect("exact contextual relation"));
                    }
                    None => println!("G{stage}_compressed_closure=cap:{cap}"),
                }
                if let Some((source, target)) = one_hole_crossing_witness(&current) {
                    assert_eq!(hole_count(&source), 1);
                    assert!(is_one_step(&source, &target));
                    assert!(!current.algebra.accept[current.eval(&source).unwrap()]);
                    assert!(current.algebra.accept[current.eval(&target).unwrap()]);
                    let path = path_to_accept(&g0, &target, 2)
                        .expect("a G2 member has a path of at most two steps to G0");
                    assert!(path.len() <= 3);
                    println!("one_hole_G{stage}_target_to_G0_steps={}", path.len() - 1);
                    println!("one_hole_G{stage}_witness_leaves={} source={source:?} target={target:?}", leaf_count(&source));
                    let mut exact_g4_witnesses = HashSet::new();
                    for predecessor in one_step_predecessors(&source) {
                        assert!(is_one_step(&predecessor, &source));
                        if current.algebra.accept[current.eval(&predecessor).unwrap()] {
                            continue;
                        }
                        let immediate_states: Vec<_> = successors(&predecessor)
                            .into_iter()
                            .map(|u| current.eval(&u).unwrap())
                            .collect();
                        if immediate_states
                            .iter()
                            .any(|&q| current.algebra.accept[q])
                        {
                            continue;
                        }
                        exact_g4_witnesses.insert(predecessor);
                    }
                    for predecessor in &exact_g4_witnesses {
                        assert_eq!(hole_count(predecessor), 1);
                        let path = path_to_accept(&g0, predecessor, 4)
                            .expect("the lifted G3 witness reaches G0 within four steps");
                        assert_eq!(path.len() - 1, 4);
                        println!(
                            "one_hole_G4_not_G3_witness_leaves={} predecessor={predecessor:?} shortest_G0_path_steps={} source_G2_rejects=true every_direct_successor_G2_rejects=true",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G4_not_G3_witness_count={}",
                        exact_g4_witnesses.len()
                    );
                    let mut exact_g5_witnesses = HashSet::new();
                    for g4_term in &exact_g4_witnesses {
                        assert!(in_g4(&current, g4_term));
                        for predecessor in one_step_predecessors(g4_term) {
                            assert!(is_one_step(&predecessor, g4_term));
                            if in_g4(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 5)
                                .expect("G4 predecessor reaches G0 within five steps");
                            assert_eq!(path.len() - 1, 5);
                            exact_g5_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &exact_g5_witnesses {
                        let path = path_to_accept(&g0, predecessor, 5)
                            .expect("G5 witness reaches G0 within five steps");
                        println!(
                            "one_hole_G5_not_G4_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G5_not_G4_witness_count={}",
                        exact_g5_witnesses.len()
                    );
                    lift_boundary_by_fixed_context(&g0, &current, source.clone(), target.clone(), true);
                    lift_boundary_by_fixed_context(&g0, &current, source, target, false);
                } else {
                    println!("one_hole_G{stage}_witness=none_in_exact_context_pair_closure");
                }
                break;
            }
            Some(raw) => {
                let raw_states = raw.algebra.accept.len();
                let raw_accepting = raw.algebra.accept.iter().filter(|&&x| x).count();
                let minimized = raw.quotient().expect("minimize exact preimage");
                println!(
                    "G{stage}_raw_states={raw_states} G{stage}_raw_accepting={raw_accepting} G{stage}_minimum_states={} G{stage}_backward_crossings={} G{stage}_hole_states={:?}",
                    minimized.algebra.accept.len(),
                    minimized.backward_crossings().expect("exact contextual relation"),
                    minimized.hole_states
                );
                current = minimized;
            }
        }
    }
}

use lemora_pure_s::symbolic::HeadShieldProtection;
use std::collections::HashSet;

fn main() {
    let automaton = HeadShieldProtection::new()
        .unwrap()
        .materialize(1, 300)
        .unwrap()
        .unwrap()
        .quotient()
        .unwrap();
    assert_eq!(automaton.hole_states.len(), 1);
    let delta = &automaton.algebra.delta;
    let accept = &automaton.algebra.accept;
    let s = automaton.algebra.leaf;
    let h = automaton.hole_states[0];

    // Coordinates are: all marks, first group only, second group only.
    let mut states = vec![[s, s, s], [h, h, s], [h, s, h]];
    let mut seen: HashSet<[usize; 3]> = states.iter().copied().collect();
    let mut i = 0;
    while i < states.len() {
        for j in 0..=i {
            for (left, right) in [(i, j), (j, i)] {
                let a = states[left];
                let b = states[right];
                let next = [
                    delta[a[0]][b[0]],
                    delta[a[1]][b[1]],
                    delta[a[2]][b[2]],
                ];
                if seen.insert(next) {
                    states.push(next);
                }
            }
        }
        i += 1;
    }

    let violations: Vec<_> = states
        .iter()
        .copied()
        .filter(|q| accept[q[0]] != (accept[q[1]] && accept[q[2]]))
        .collect();
    assert_eq!(states.len(), 136);
    assert_eq!(states.len() * states.len(), 18_496);
    assert!(violations.is_empty(), "independence violations: {violations:?}");

    let contextual_pairs = automaton.step_pairs().unwrap();
    let crossing_count = contextual_pairs
        .iter()
        .enumerate()
        .flat_map(|(from, row)| row.iter().enumerate().map(move |(to, &edge)| (from, to, edge)))
        .filter(|&(from, to, edge)| edge && accept[from] && !accept[to])
        .count();
    let pair_list: Vec<_> = contextual_pairs.iter().enumerate()
        .flat_map(|(from, row)| row.iter().enumerate()
            .filter_map(move |(to, &edge)| edge.then_some((from, to))))
        .collect();
    let expected_pairs = vec![
        (1, 1), (3, 1), (3, 3), (3, 4), (3, 13), (3, 18), (3, 25),
        (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (9, 19), (10, 10),
        (13, 13), (14, 9), (14, 14), (14, 19), (15, 15), (16, 16),
        (17, 17), (18, 18), (19, 19), (20, 20), (23, 23), (24, 24),
        (25, 25),
    ];
    assert_eq!(pair_list, expected_pairs);
    assert_eq!(crossing_count, 0);
    println!("G contextual state pairs: [");
    for (from, row) in contextual_pairs.iter().enumerate() {
        for (to, &edge) in row.iter().enumerate() {
            if edge {
                println!("  ({from}, {to}),");
            }
        }
    }
    println!("]");
    println!("contextual audit: {} pairs, {crossing_count} accepting-to-rejecting crossings", contextual_pairs.iter().flatten().filter(|&&edge| edge).count());
    let unsafe_states = automaton.unsafe_states().unwrap();
    let unsafe_ids: Vec<_> = unsafe_states.iter().enumerate()
        .filter_map(|(q, &bad)| bad.then_some(q)).collect();
    let unsafe_accepting: Vec<_> = unsafe_ids.iter().copied()
        .filter(|&q| accept[q]).collect();
    assert_eq!(unsafe_ids, vec![3]);
    assert!(unsafe_accepting.is_empty());
    println!("unsafe states: {unsafe_ids:?}; unsafe accepting states: {unsafe_accepting:?}");

    let mut pure_states = vec![s];
    let mut pure_seen = HashSet::from([s]);
    let mut pi = 0;
    while pi < pure_states.len() {
        for pj in 0..=pi {
            for (left, right) in [(pi, pj), (pj, pi)] {
                let next = delta[pure_states[left]][pure_states[right]];
                if pure_seen.insert(next) {
                    pure_states.push(next);
                }
            }
        }
        pi += 1;
    }
    let pure_rejecting: Vec<_> = pure_states.iter().copied()
        .filter(|&q| !accept[q]).collect();
    assert!(pure_rejecting.is_empty(), "rejecting pure states: {pure_rejecting:?}");
    println!("pure G closure: {pure_states:?} ({} states), all accepting", pure_states.len());

    println!("reachable G mark triples: [");
    for [all, first, second] in states {
        println!("  ({all}, {first}, {second}),");
    }
    println!("]");
    println!("audit: 136 states, 18496 ordered transitions, 0 violations");
}

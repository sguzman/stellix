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

    println!("reachable G mark triples: [");
    for [all, first, second] in states {
        println!("  ({all}, {first}, {second}),");
    }
    println!("]");
    println!("audit: 136 states, 18496 ordered transitions, 0 violations");
}

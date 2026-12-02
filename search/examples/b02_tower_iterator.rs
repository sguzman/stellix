//! Check the exact positive-tower iterator macro used as an alternative
//! counter representation: T_(k+1) step seed ->^LO^2 step seed (T_k step seed).
use lemora_pure_s::{app, Order, Side, Term};

fn tower(n: usize) -> Term {
    let b = app(Term::S, Term::S);
    let a = app(app(Term::S, b.clone()), b.clone());
    (0..n).fold(a, |t, _| app(b.clone(), t))
}

fn trees(leaves: usize) -> Vec<Term> {
    if leaves == 1 {
        return vec![Term::S];
    }
    let mut result = Vec::new();
    for left_size in 1..leaves {
        for left in trees(left_size) {
            for right in trees(leaves - left_size) {
                result.push(app(left.clone(), right));
            }
        }
    }
    result
}

fn controls() -> Vec<Term> {
    (1..=3).flat_map(trees).collect()
}

fn positive_iterator_case(level: usize, step: &Term, seed: &Term) {
    assert!(level > 0);
    let start = app(app(tower(level), step.clone()), seed.clone());
    let mut current = start;

    let first_redex = current.redexes(Order::LeftOuter);
    assert_eq!(first_redex.first(), Some(&vec![Side::L]));
    current = current
        .contract(first_redex.first().unwrap(), 1_000_000)
        .unwrap();

    let second_redex = current.redexes(Order::LeftOuter);
    assert_eq!(second_redex.first(), Some(&vec![]));
    current = current
        .contract(second_redex.first().unwrap(), 1_000_000)
        .unwrap();

    let expected = app(
        app(step.clone(), seed.clone()),
        app(app(tower(level - 1), step.clone()), seed.clone()),
    );
    assert_eq!(current, expected);
}

fn positive_s_dispatch_case(level: usize, zero: &Term, positive: &Term) {
    assert!(level > 0);
    let step = app(Term::S, zero.clone());
    let predecessor = app(app(tower(level - 1), step.clone()), positive.clone());
    let expected = app(
        app(zero.clone(), predecessor.clone()),
        app(positive.clone(), predecessor),
    );
    let mut current = app(app(tower(level), step), positive.clone());

    for path in [vec![Side::L], vec![], vec![]] {
        let redexes = current.redexes(Order::LeftOuter);
        assert_eq!(redexes.first(), Some(&path));
        current = current.contract(&path, 1_000_000).unwrap();
    }
    assert_eq!(current, expected);
}

fn zero_iterator_case(step: &Term, seed: &Term) {
    let mut current = app(app(tower(0), step.clone()), seed.clone());
    let tail = app(
        app(step.clone(), app(app(Term::S, Term::S), step.clone())),
        seed.clone(),
    );
    let expected = app(
        app(seed.clone(), tail.clone()),
        app(app(step.clone(), seed.clone()), tail),
    );
    let expected_paths = [vec![Side::L], vec![Side::L], vec![], vec![Side::L], vec![]];
    for path in expected_paths {
        let redexes = current.redexes(Order::LeftOuter);
        assert_eq!(redexes.first(), Some(&path));
        current = current.contract(&path, 1_000_000).unwrap();
    }
    assert_eq!(current, expected);
}

fn tower_ss_iterated_case(level: usize) {
    let b = app(Term::S, Term::S);
    let tail = app(app(Term::S, app(b.clone(), Term::S)), Term::S);
    let zero = app(
        app(Term::S, tail.clone()),
        app(app(Term::S, Term::S), tail),
    );
    let expected = (0..level).fold(zero, |body, _| app(b.clone(), body));
    let mut current = app(app(tower(level), Term::S), Term::S);
    let steps = 2 * level + 5;

    for _ in 0..steps {
        let address = current
            .redexes(Order::LeftOuter)
            .first()
            .cloned()
            .expect("the tower iterator has another strict-LO redex");
        current = current.contract(&address, 1_000_000).unwrap();
    }

    assert_eq!(current, expected);
    assert!(current.redexes(Order::LeftOuter).is_empty());
}

fn main() {
    let candidates = controls();
    let mut cases = 0usize;
    let mut zero_cases = 0usize;
    for step in &candidates {
        for seed in &candidates {
            zero_iterator_case(step, seed);
            zero_cases += 1;
        }
    }
    for level in 1..=5 {
        for step in &candidates {
            for seed in &candidates {
                positive_iterator_case(level, step, seed);
                cases += 1;
            }
        }
    }
    println!(
        "b02_tower_iterator_zero_cases={} zero_lo_steps=5 positive_levels=1..5 positive_cases={} positive_lo_steps=2 step_terms={} seed_terms={}",
        zero_cases, cases, candidates.len(), candidates.len()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positive_towers_expose_one_recursive_predecessor() {
        let candidates = controls();
        for step in &candidates {
            for seed in &candidates {
                zero_iterator_case(step, seed);
            }
        }
        for level in 1..=5 {
            for step in &candidates {
                for seed in &candidates {
                    positive_iterator_case(level, step, seed);
                }
            }
        }
    }

    #[test]
    fn s_seed_tower_accumulates_exactly_one_b_frame_per_level() {
        for level in 0..=8 {
            tower_ss_iterated_case(level);
        }
    }

    #[test]
    fn positive_tower_dispatches_predecessor_to_both_s_continuations() {
        let candidates = controls();
        for level in 1..=5 {
            for zero in &candidates {
                for positive in &candidates {
                    positive_s_dispatch_case(level, zero, positive);
                }
            }
        }
    }
}

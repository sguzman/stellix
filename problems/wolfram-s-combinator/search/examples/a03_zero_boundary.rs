//! Targeted boundary test for the tower S-dispatch: does its zero payload q
//! coincide with the positive predecessor p_0 under small inert controls?
//! This checks one exact decoder (syntactic or LO-normal-form equality), not
//! all possible counter decoders.

use lemora_pure_s::{app, Order, Term};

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

#[derive(Debug)]
enum Normalization {
    Normal(Term),
    StepCap,
    LeafCap,
}

fn normalize_lo(mut term: Term, max_steps: usize, max_leaves: usize) -> Normalization {
    for _ in 0..max_steps {
        let Some(address) = term.redexes(Order::LeftOuter).first().cloned() else {
            return Normalization::Normal(term);
        };
        match term.contract(&address, max_leaves) {
            Ok(next) => term = next,
            Err(lemora_pure_s::Error::LeafLimit) => return Normalization::LeafCap,
            Err(_) => unreachable!("redex address came from the current term"),
        }
    }
    if term.redexes(Order::LeftOuter).is_empty() {
        Normalization::Normal(term)
    } else {
        Normalization::StepCap
    }
}

#[derive(Default, Debug)]
struct Counts {
    cases: usize,
    raw_equal: usize,
    normal_equal: usize,
    normal_different: usize,
    step_caps: usize,
    leaf_caps: usize,
}

fn search() -> Counts {
    let b = app(Term::S, Term::S);
    let candidates = controls();
    let mut counts = Counts::default();
    for x in &candidates {
        let step = app(Term::S, x.clone());
        for seed in &candidates {
            counts.cases += 1;
            let positive_zero_counter = app(app(tower(0), step.clone()), seed.clone());
            let zero_payload = app(
                app(step.clone(), app(b.clone(), step.clone())),
                seed.clone(),
            );
            if positive_zero_counter == zero_payload {
                counts.raw_equal += 1;
            }
            match (
                normalize_lo(positive_zero_counter, 256, 65_536),
                normalize_lo(zero_payload, 256, 65_536),
            ) {
                (Normalization::Normal(a), Normalization::Normal(b)) if a == b => {
                    counts.normal_equal += 1;
                }
                (Normalization::Normal(_), Normalization::Normal(_)) => {
                    counts.normal_different += 1;
                }
                (Normalization::StepCap, _) | (_, Normalization::StepCap) => {
                    counts.step_caps += 1;
                }
                (Normalization::LeafCap, _) | (_, Normalization::LeafCap) => {
                    counts.leaf_caps += 1;
                }
            }
        }
    }
    counts
}

fn main() {
    let counts = search();
    println!(
        "a03_zero_boundary cases={} raw_equal={} normal_equal={} normal_different={} step_caps={} leaf_caps={} controls_per_side={}",
        counts.cases,
        counts.raw_equal,
        counts.normal_equal,
        counts.normal_different,
        counts.step_caps,
        counts.leaf_caps,
        controls().len()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_zero_boundary_search_accounts_for_every_pair() {
        let counts = search();
        assert_eq!(counts.cases, 16);
        assert_eq!(
            counts.raw_equal
                + counts.normal_equal
                + counts.normal_different
                + counts.step_caps
                + counts.leaf_caps,
            counts.cases
        );
        assert_eq!(
            (
                counts.raw_equal,
                counts.normal_equal,
                counts.normal_different,
                counts.step_caps,
                counts.leaf_caps,
            ),
            (0, 0, 1, 15, 0)
        );
    }
}

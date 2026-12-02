//! Verify the exact strict-LO active-frontier traces proved in A01Selector.lean.
//! The selected continuation moves to the left edge while the other branch is
//! retained as a trailing argument; the latter is retained, not inert.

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
    let mut out = Vec::new();
    for left_size in 1..leaves {
        for left in trees(left_size) {
            for right in trees(leaves - left_size) {
                out.push(app(left.clone(), right));
            }
        }
    }
    out
}

fn lo_steps(mut term: Term, steps: usize) -> Term {
    for _ in 0..steps {
        term = term
            .step(Order::LeftOuter, 1_000_000)
            .expect("LO reduction stays within the explicit leaf cap")
            .expect("the expected trace has a next redex");
    }
    term
}

fn positive_case(k: usize, a: &Term, b: &Term, c: &Term, d: &Term) {
    let step = app(Term::S, app(app(Term::S, a.clone()), b.clone()));
    let zero = app(app(Term::S, c.clone()), d.clone());
    let predecessor = app(app(tower(k), step.clone()), zero.clone());
    let input = app(app(tower(k + 1), step.clone()), zero.clone());
    let expected = app(
        app(
            app(a.clone(), predecessor.clone()),
            app(b.clone(), predecessor.clone()),
        ),
        app(zero, predecessor),
    );
    assert_eq!(lo_steps(input, 4), expected);
}

fn zero_case(a: &Term, b: &Term, c: &Term, d: &Term) {
    let step = app(Term::S, app(app(Term::S, a.clone()), b.clone()));
    let zero = app(app(Term::S, c.clone()), d.clone());
    let big = app(Term::S, Term::S);
    let payload = app(app(step.clone(), app(big, step.clone())), zero.clone());
    let input = app(app(tower(0), step.clone()), zero.clone());
    let expected = app(
        app(
            app(c.clone(), payload.clone()),
            app(d.clone(), payload.clone()),
        ),
        app(app(step, zero), payload),
    );
    assert_eq!(lo_steps(input, 6), expected);
}

fn all_cases() -> (usize, usize) {
    let controls = (1..=3).flat_map(trees).collect::<Vec<_>>();
    let mut positive = 0;
    let mut zero = 0;
    for a in &controls {
        for b in &controls {
            for c in &controls {
                for d in &controls {
                    for k in 0..=3 {
                        positive_case(k, a, b, c, d);
                        positive += 1;
                    }
                    zero_case(a, b, c, d);
                    zero += 1;
                }
            }
        }
    }
    (positive, zero)
}

fn main() {
    let (positive, zero) = all_cases();
    println!(
        "a03_garbage_frontier controls_per_slot=4 positive_cases={positive} positive_steps=4 zero_cases={zero} zero_steps=6"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_frontier_paths_match_quantified_lean_formulas() {
        assert_eq!(all_cases(), (1_024, 256));
    }
}

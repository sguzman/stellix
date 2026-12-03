//! Check the one-step pure-S counter increment that retains the previous tower.
//!
//! With B = S S and T_(n+1) = B T_n, the redex
//!     S S B T_n
//! contracts to the frozen history frame
//!     S T_n T_(n+1).
//! Lean proves this for every n; this example checks exact trees and normality
//! for a finite range using the independent Rust reducer.

use lemora_pure_s::{app, Error, Order, Term};

fn s() -> Term {
    Term::S
}

fn b() -> Term {
    app(s(), s())
}

fn tower(n: usize) -> Term {
    let base = app(app(s(), b()), b());
    (0..n).fold(base, |tail, _| app(b(), tail))
}

fn lo_step(term: &Term, cap: usize) -> Result<Option<Term>, Error> {
    term.step(Order::LeftOuter, cap)
}

fn main() -> Result<(), Error> {
    const MAX_LEAVES: usize = 1_000_000;
    const MAX_LEVEL: usize = 32;

    for n in 0..=MAX_LEVEL {
        let old = tower(n);
        let new = tower(n + 1);
        assert_eq!(lo_step(&old, MAX_LEAVES)?, None, "old tower n={n}");
        assert_eq!(lo_step(&new, MAX_LEAVES)?, None, "new tower n={n}");

        let input = app(app(app(s(), s()), b()), old.clone());
        let expected_frame = app(app(s(), old), new);
        let actual = lo_step(&input, MAX_LEAVES)?.expect("increment redex");
        assert_eq!(actual, expected_frame, "archive increment n={n}");
        assert_eq!(
            lo_step(&actual, MAX_LEAVES)?,
            None,
            "resulting history frame n={n}"
        );

        let expected_input_leaves = 4 + 5 + 2 * n;
        let expected_output_leaves = 3 + 2 * (5 + 2 * n);
        assert_eq!(input.leaves()?, expected_input_leaves);
        assert_eq!(actual.leaves()?, expected_output_leaves);
    }

    println!("archive_increment_cases={}", MAX_LEVEL + 1);
    println!("input= S S (S S) T_n");
    println!("output= S T_n T_(n+1), full-LO normal for sampled n");
    Ok(())
}

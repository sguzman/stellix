//! Replay the archive-frame / tower-selector composition from B06ArchiveDispatch.lean.
//!
//! A retained frame S T_n T_(n+1), applied to S x, first becomes
//! T_n (S x) (T_(n+1) (S x)). The A02 selector then gives a distinct
//! zero/positive head residual under strict leftmost-outermost reduction.

#[derive(Clone, Debug, Eq, PartialEq)]
enum Expr {
    S,
    Var(u8),
    App(Box<Expr>, Box<Expr>),
}

fn app(left: Expr, right: Expr) -> Expr {
    Expr::App(Box::new(left), Box::new(right))
}

fn apply(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(head, app)
}

fn b() -> Expr {
    app(Expr::S, Expr::S)
}

fn tower(n: usize) -> Expr {
    let b = b();
    let mut result = apply(Expr::S, [b.clone(), b.clone()]);
    for _ in 0..n {
        result = app(b.clone(), result);
    }
    result
}

fn root_contract(term: &Expr) -> Option<Expr> {
    let Expr::App(left, z) = term else {
        return None;
    };
    let Expr::App(left_left, y) = left.as_ref() else {
        return None;
    };
    let Expr::App(head, x) = left_left.as_ref() else {
        return None;
    };
    if **head != Expr::S {
        return None;
    }
    Some(app(
        app((**x).clone(), (**z).clone()),
        app((**y).clone(), (**z).clone()),
    ))
}

fn lo_step(term: &Expr) -> Option<Expr> {
    if let Some(next) = root_contract(term) {
        return Some(next);
    }
    let Expr::App(left, right) = term else {
        return None;
    };
    if let Some(next_left) = lo_step(left) {
        return Some(app(next_left, (**right).clone()));
    }
    lo_step(right).map(|next_right| app((**left).clone(), next_right))
}

fn leaves(term: &Expr) -> usize {
    match term {
        Expr::S | Expr::Var(_) => 1,
        Expr::App(left, right) => leaves(left) + leaves(right),
    }
}

fn occurrences(term: &Expr, var: u8) -> usize {
    match term {
        Expr::S => 0,
        Expr::Var(found) => usize::from(*found == var),
        Expr::App(left, right) => occurrences(left, var) + occurrences(right, var),
    }
}

fn head_var(term: &Expr) -> Option<u8> {
    let mut head = term;
    while let Expr::App(left, _) = head {
        head = left;
    }
    match head {
        Expr::Var(v) => Some(*v),
        Expr::S | Expr::App(_, _) => None,
    }
}

fn spine_arity(term: &Expr) -> usize {
    let mut arity = 0;
    let mut cursor = term;
    while let Expr::App(left, _) = cursor {
        arity += 1;
        cursor = left;
    }
    arity
}

fn archive_invoke(n: usize, x: Expr) -> Expr {
    let frame = apply(Expr::S, [tower(n), tower(n + 1)]);
    app(frame, app(Expr::S, x))
}

fn expected_zero(x: Expr) -> Expr {
    let step = app(Expr::S, x);
    let seed = app(tower(1), step.clone());
    let tail = apply(step.clone(), [app(b(), step.clone()), seed.clone()]);
    app(app(seed.clone(), tail.clone()), app(app(step, seed), tail))
}

fn expected_zero_callback(x: Expr) -> Expr {
    let step = app(Expr::S, x.clone());
    let seed = app(tower(1), step.clone());
    let tail = apply(step.clone(), [app(b(), step.clone()), seed.clone()]);
    let copied_tail = apply(step, [seed, tail.clone()]);
    let predecessor = apply(tower(0), [app(Expr::S, x.clone()), tail.clone()]);
    app(
        app(app(x, predecessor.clone()), app(tail, predecessor)),
        copied_tail,
    )
}

fn expected_positive(k: usize, x: Expr) -> Expr {
    let step = app(Expr::S, x.clone());
    let seed = app(tower(k + 2), step.clone());
    let predecessor = apply(tower(k), [step, seed.clone()]);
    app(app(x, predecessor.clone()), app(seed, predecessor))
}

fn reduce_exactly(mut term: Expr, steps: usize) -> Expr {
    for _ in 0..steps {
        term = lo_step(&term).expect("expected LO contraction");
    }
    term
}

fn main() {
    const MAX_LEVEL: usize = 8;
    let x = Expr::Var(0);
    let passive_register = Expr::Var(1);

    for n in 0..=MAX_LEVEL {
        if n == 0 {
            let callback = reduce_exactly(archive_invoke(n, x.clone()), 9);
            assert_eq!(callback, expected_zero_callback(x.clone()));
            assert_eq!(head_var(&callback), Some(0));
            assert!(occurrences(&callback, 0) > 0);

            let callback_with_register = reduce_exactly(
                app(archive_invoke(n, x.clone()), passive_register.clone()),
                9,
            );
            assert_eq!(
                callback_with_register,
                app(expected_zero_callback(x.clone()), passive_register.clone())
            );
            assert_eq!(occurrences(&callback_with_register, 1), 1);
            assert_eq!(spine_arity(&callback), 3);
            println!(
                "archive_zero_callback\tlo_steps=9\tselected_head_var={:?}\tmarker_occurrences={}\tregister_occurrences={}\tspine_arity={}\tleaves={}",
                head_var(&callback),
                occurrences(&callback, 0),
                occurrences(&callback_with_register, 1),
                spine_arity(&callback),
                leaves(&callback)
            );
        }
        let expected = if n == 0 {
            expected_zero(x.clone())
        } else {
            expected_positive(n - 1, x.clone())
        };
        let steps = if n == 0 { 6 } else { 4 };
        let actual = reduce_exactly(archive_invoke(n, x.clone()), steps);
        assert_eq!(actual, expected, "archive selector n={n}");
        if n == 0 {
            assert_eq!(head_var(&actual), None);
        } else {
            assert_eq!(head_var(&actual), Some(0));
        }
        assert!(occurrences(&actual, 0) > 0, "continuation erased at n={n}");
        let actual_with_register = reduce_exactly(
            app(archive_invoke(n, x.clone()), passive_register.clone()),
            steps,
        );
        assert_eq!(
            actual_with_register,
            app(expected.clone(), passive_register.clone()),
            "register suffix changed at n={n}"
        );
        assert_eq!(occurrences(&actual_with_register, 1), 1);
        assert_eq!(spine_arity(&actual), if n == 0 { 5 } else { 2 });
        println!(
            "archive_dispatch_n={n}\tlo_steps={steps}\tselected_head_var={:?}\tmarker_occurrences={}\tregister_occurrences={}\tspine_arity={}\tleaves={}",
            head_var(&actual),
            occurrences(&actual, 0),
            occurrences(&actual_with_register, 1),
            spine_arity(&actual),
            leaves(&actual)
        );
    }
}

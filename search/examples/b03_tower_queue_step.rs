//! Trace the A02 tower discriminator inside one native-S queue-cell redex.
//!
//! This is a candidate adapter check, not a cyclic-tag simulator: it verifies
//! that a positive tower tag can leave the old queue tail as the active head
//! while retaining the generated terms as arguments.

#[derive(Clone, Debug, Eq, PartialEq)]
enum Expr {
    S,
    Var(u8),
    App(Box<Expr>, Box<Expr>),
}

fn app(left: Expr, right: Expr) -> Expr {
    Expr::App(Box::new(left), Box::new(right))
}

fn apply(mut head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    for arg in args {
        head = app(head, arg);
    }
    head
}

fn queue_cell(tag: Expr, tail: Expr) -> Expr {
    apply(Expr::S, [tag, tail])
}

fn b() -> Expr {
    app(Expr::S, Expr::S)
}

fn tower_zero() -> Expr {
    let b = b();
    app(app(Expr::S, b.clone()), b)
}

fn tower(n: usize) -> Expr {
    let b = b();
    let mut result = tower_zero();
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

/// Contract the leftmost-outermost redex along the active left spine.
fn head_step(term: &Expr) -> Option<Expr> {
    if let Some(next) = root_contract(term) {
        return Some(next);
    }
    let Expr::App(left, right) = term else {
        return None;
    };
    head_step(left).map(|next| app(next, (**right).clone()))
}

fn spine_head(term: &Expr) -> &Expr {
    let mut current = term;
    while let Expr::App(left, _) = current {
        current = left;
    }
    current
}

fn head_variable(term: &Expr) -> Option<u8> {
    match spine_head(term) {
        Expr::Var(variable) => Some(*variable),
        _ => None,
    }
}

fn spine_args(term: &Expr) -> Vec<&Expr> {
    let mut current = term;
    let mut args = Vec::new();
    while let Expr::App(left, right) = current {
        args.push(right.as_ref());
        current = left;
    }
    args.reverse();
    args
}

fn leaves(term: &Expr) -> usize {
    match term {
        Expr::S | Expr::Var(_) => 1,
        Expr::App(left, right) => leaves(left) + leaves(right),
    }
}

fn variable_occurrences(term: &Expr, needle: u8) -> usize {
    match term {
        Expr::S => 0,
        Expr::Var(variable) => usize::from(*variable == needle),
        Expr::App(left, right) => {
            variable_occurrences(left, needle) + variable_occurrences(right, needle)
        }
    }
}

/// The three terms left in the positive branch, parameterized by the old tail.
fn positive_suffix(tail: Expr, step: &Expr) -> Vec<Expr> {
    let y = app(tail, step.clone());
    let p = apply(tower(0), [step.clone(), y.clone()]);
    let yp = app(y.clone(), p.clone());
    let seed = app(p, yp.clone());
    let q = apply(yp.clone(), [app(b(), yp.clone()), seed.clone()]);
    vec![yp.clone(), q.clone(), apply(yp, [seed, q])]
}

/// Replace every exact occurrence of `needle` by a fresh symbolic marker.
fn abstract_subterm(term: &Expr, needle: &Expr, marker: u8) -> Expr {
    if term == needle {
        return Expr::Var(marker);
    }
    match term {
        Expr::S | Expr::Var(_) => term.clone(),
        Expr::App(left, right) => app(
            abstract_subterm(left, needle, marker),
            abstract_subterm(right, needle, marker),
        ),
    }
}

fn trace_n(mut term: Expr, steps: usize, label: &str) -> Expr {
    println!(
        "{label}: start leaves={} spine_args={}",
        leaves(&term),
        spine_args(&term).len()
    );
    for i in 1..=steps {
        term = head_step(&term).unwrap_or_else(|| panic!("{label}: stuck before step {i}"));
    }
    println!(
        "{label}: after {steps} LO steps leaves={} spine_args={}",
        leaves(&term),
        spine_args(&term).len()
    );
    term
}

fn main() {
    // Distinct inert end marker, followed by a second queue cell tagged T0.
    let end = Expr::Var(9);
    let tail = apply(Expr::S, [tower(0), end.clone()]);
    let tag = tower(1);
    let x = app(Expr::S, tower(0));
    let step = app(Expr::S, x.clone());
    let y = app(tail.clone(), step.clone());

    // The zero tag also advances to the same tail, with its own retained
    // iterator suffix. This is the baseline against which the positive route
    // must encode an appendant or branch action.
    let zero_input = app(app(app(Expr::S, tower(0)), tail.clone()), step.clone());
    let after_zero_cell = trace_n(zero_input, 1, "zero-queue-cell");
    assert_eq!(after_zero_cell, app(app(tower(0), step.clone()), y.clone()));
    let after_zero_tag = trace_n(after_zero_cell, 5, "zero-tag");
    let zero_tail = apply(step.clone(), [app(b(), step.clone()), y.clone()]);
    let zero_second = apply(step.clone(), [y.clone(), zero_tail.clone()]);
    assert_eq!(after_zero_tag, apply(y.clone(), [zero_tail, zero_second]));

    // Cons(tag, tail) step -> tag step (tail step), exactly one S rule.
    let input = app(app(app(Expr::S, tag.clone()), tail.clone()), step.clone());
    let after_cell = trace_n(input, 1, "queue-cell");
    assert_eq!(after_cell, app(app(tag, step.clone()), y.clone()));

    // A02 positive branch: T1 (S x) y -> x p (y p), three contractions.
    let p = apply(tower(0), [step.clone(), y.clone()]);
    let after_positive = trace_n(after_cell, 3, "positive-dispatch");
    assert_eq!(
        after_positive,
        apply(x, [p.clone(), app(y.clone(), p.clone())])
    );

    // The proposed appender x = S T0 exposes T0 as the next zero iterator.
    let after_append = trace_n(after_positive, 1, "append-prefix");
    let yp = app(y.clone(), p.clone());
    let seed = app(p.clone(), yp.clone());
    let step0 = yp;
    assert_eq!(after_append, apply(tower(0), [step0.clone(), seed.clone()]));

    // A02's five-step zero iterator, then another five-step zero iterator
    // inside p with all generated suffix terms retained in order.
    let after_zero = trace_n(after_append, 5, "appended-zero");
    let tail0 = apply(step0.clone(), [app(b(), step0.clone()), seed.clone()]);
    let step0_seed_tail = apply(step0, [seed.clone(), tail0.clone()]);
    let after_zero_expected = apply(seed.clone(), [tail0.clone(), step0_seed_tail.clone()]);
    assert_eq!(after_zero, after_zero_expected);

    let p_suffix = vec![app(y.clone(), p.clone()), tail0, step0_seed_tail];
    assert_eq!(p_suffix, positive_suffix(tail.clone(), &step));
    let reference_contexts = p_suffix
        .iter()
        .map(|term| abstract_subterm(term, &y, 10))
        .collect::<Vec<_>>();
    let alternate_tails = [
        apply(Expr::S, [tower(1), end.clone()]),
        apply(Expr::S, [tower(0), apply(Expr::S, [tower(1), end.clone()])]),
        end.clone(),
    ];
    for alternate_tail in alternate_tails {
        let alternate_y = app(alternate_tail.clone(), step.clone());
        let alternate_suffix = positive_suffix(alternate_tail, &step);
        let contexts = alternate_suffix
            .iter()
            .map(|term| abstract_subterm(term, &alternate_y, 10))
            .collect::<Vec<_>>();
        assert_eq!(contexts, reference_contexts);
        assert!(contexts
            .iter()
            .all(|term| variable_occurrences(term, 9) == 0));
    }
    println!(
        "relative-context: positive suffix factors through the active tail in all 4 tested tails"
    );

    // Put each relative context back into the same queue-cell interface.
    // Its first two LO contractions should expose the old queue's head tag,
    // demonstrating that the context initially replays the consumed tail.
    let new_tail = queue_cell(tower(0), end.clone());
    for old_tag in [tower(0), tower(1)] {
        let old_tail = queue_cell(old_tag.clone(), end.clone());
        let old_y = app(old_tail.clone(), step.clone());
        let old_p = apply(tower(0), [step.clone(), old_y.clone()]);
        let old_u = app(old_y.clone(), old_p.clone());
        let old_v = app(old_p.clone(), old_u.clone());
        let old_w = apply(old_u.clone(), [app(b(), old_u.clone()), old_v.clone()]);
        let contexts = positive_suffix(old_tail.clone(), &step);
        assert_eq!(
            contexts,
            vec![
                old_u.clone(),
                old_w.clone(),
                apply(old_u.clone(), [old_v.clone(), old_w.clone()])
            ]
        );
        let old_end_step = app(end.clone(), step.clone());
        let new_tail_step = app(new_tail.clone(), step.clone());
        for (i, context) in contexts.into_iter().enumerate() {
            let start = app(queue_cell(context.clone(), new_tail.clone()), step.clone());
            let after_new_cell = head_step(&start).expect("new queue cell should contract");
            assert_eq!(
                after_new_cell,
                apply(context, [step.clone(), new_tail_step.clone()])
            );
            let after_old_cell =
                head_step(&after_new_cell).expect("relative context should replay old cell");
            let extra = match i {
                0 => vec![old_p.clone(), step.clone(), new_tail_step.clone()],
                1 => vec![
                    old_p.clone(),
                    app(b(), old_u.clone()),
                    old_v.clone(),
                    step.clone(),
                    new_tail_step.clone(),
                ],
                2 => vec![
                    old_p.clone(),
                    old_v.clone(),
                    old_w.clone(),
                    step.clone(),
                    new_tail_step.clone(),
                ],
                _ => unreachable!(),
            };
            let expected = apply(
                old_tag.clone(),
                [step.clone(), old_end_step.clone()]
                    .into_iter()
                    .chain(extra),
            );
            assert_eq!(
                after_old_cell, expected,
                "relative context {i} did not expose the old tag"
            );
        }
    }
    println!("relative-context replay: all 3 contexts expose the old T0/T1 head tag in their first internal contraction");

    let archive_counts = p_suffix
        .iter()
        .map(|term| variable_occurrences(term, 9))
        .collect::<Vec<_>>();
    assert!(archive_counts.iter().all(|count| *count > 0));
    assert!(p_suffix
        .iter()
        .all(|term| term != &tower(0) && term != &tower(1)));
    println!("positive-suffix: terminal-marker occurrences={archive_counts:?}; no term is literally T0 or T1");
    let mut nested = apply(p, p_suffix.clone());
    let nested_start = nested.clone();
    println!(
        "nested-zero: start leaves={} spine_args={}",
        leaves(&nested),
        spine_args(&nested).len()
    );
    for i in 1..=5 {
        nested = head_step(&nested).unwrap_or_else(|| panic!("nested-zero: stuck before step {i}"));
    }
    println!(
        "nested-zero: after 5 LO steps leaves={} spine_args={}",
        leaves(&nested),
        spine_args(&nested).len()
    );
    let nested_tail = apply(step.clone(), [app(b(), step.clone()), y.clone()]);
    let nested_result = apply(
        y.clone(),
        [
            nested_tail.clone(),
            apply(step.clone(), [y.clone(), nested_tail.clone()]),
        ],
    );
    let expected_nested = apply(nested_result, p_suffix.clone());
    assert_eq!(nested, expected_nested);
    assert_ne!(nested_start, nested);

    // The active head is the old tail's S cell. Its first native contraction
    // consumes that cell, yielding the next tag applied to step and tail.
    assert_eq!(spine_head(&nested), &Expr::S);
    let next = head_step(&nested).expect("the old queue tail should be active");
    let next_tail = app(end.clone(), step.clone());
    let end_tag = apply(tower(0), [step.clone(), next_tail.clone()]);
    let nested_tail = apply(step.clone(), [app(b(), step.clone()), y.clone()]);
    let nested_suffix = apply(step.clone(), [y.clone(), nested_tail.clone()]);
    let expected_next = apply(
        end_tag.clone(),
        [nested_tail.clone(), nested_suffix.clone()]
            .into_iter()
            .chain(p_suffix.clone()),
    );
    assert_eq!(next, expected_next);
    println!("next-cell: contracted the old tail cell; next tag is T0 and generated suffix remains attached");

    // Process that T0 cell with the sentinel as its tail. The active head
    // reaches End, while all three positive-route terms are still suffix data.
    let carried_suffix = [nested_tail, nested_suffix]
        .into_iter()
        .chain(p_suffix.clone())
        .collect::<Vec<_>>();
    let terminal = trace_n(next.clone(), 5, "second-cell-zero");
    let terminal_seed = app(end.clone(), step.clone());
    let terminal_tail = apply(
        step.clone(),
        [app(b(), step.clone()), terminal_seed.clone()],
    );
    let terminal_second = apply(step.clone(), [terminal_seed.clone(), terminal_tail.clone()]);
    let expected_terminal = apply(
        terminal_seed,
        [terminal_tail, terminal_second]
            .into_iter()
            .chain(carried_suffix),
    );
    assert_eq!(terminal, expected_terminal);
    assert_eq!(head_variable(&terminal), Some(9));
    println!("sentinel: active head is End; positive-route suffix is retained but not consumed");
    println!("b03_tower_queue_step: exact candidate trace passed (not a full CTS step)");
}

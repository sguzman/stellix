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

fn lo_step_with_address(term: &Expr) -> Option<(Expr, String)> {
    if let Some(next) = root_contract(term) {
        return Some((next, String::new()));
    }
    let Expr::App(left, right) = term else {
        return None;
    };
    if let Some((next_left, address)) = lo_step_with_address(left) {
        return Some((app(next_left, (**right).clone()), format!("L{address}")));
    }
    lo_step_with_address(right)
        .map(|(next_right, address)| (app((**left).clone(), next_right), format!("R{address}")))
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

fn spine_argument_leaf_counts(term: &Expr) -> Vec<usize> {
    let mut counts = Vec::new();
    let mut cursor = term;
    while let Expr::App(left, right) = cursor {
        counts.push(leaves(right));
        cursor = left;
    }
    counts.reverse();
    counts
}

fn spine_arguments(term: &Expr) -> Vec<&Expr> {
    let mut arguments = Vec::new();
    let mut cursor = term;
    while let Expr::App(left, right) = cursor {
        arguments.push(right.as_ref());
        cursor = left;
    }
    arguments.reverse();
    arguments
}

fn at_address<'a>(mut term: &'a Expr, address: &str) -> &'a Expr {
    for side in address.chars() {
        let Expr::App(left, right) = term else {
            panic!("invalid LO address {address}");
        };
        term = match side {
            'L' => left,
            'R' => right,
            _ => panic!("invalid LO address {address}"),
        };
    }
    term
}

fn root_redex_argument_leaf_counts(term: &Expr) -> Option<(usize, usize, usize)> {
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
    Some((leaves(x), leaves(y), leaves(z)))
}

fn pretty_labeled(term: &Expr, labels: &[(&str, &Expr)], depth: usize) -> String {
    if let Some((name, _)) = labels.iter().find(|(_, value)| *value == term) {
        return (*name).to_string();
    }
    match term {
        Expr::S => "S".to_string(),
        Expr::Var(value) => format!("v{value}"),
        Expr::App(left, right) if depth > 0 => format!(
            "({} {})",
            pretty_labeled(left, labels, depth - 1),
            pretty_labeled(right, labels, depth - 1)
        ),
        Expr::App(_, _) => "…".to_string(),
    }
}

fn archive_invoke(n: usize, x: Expr) -> Expr {
    let frame = archive_frame(n);
    app(frame, app(Expr::S, x))
}

fn archive_frame(n: usize) -> Expr {
    apply(Expr::S, [tower(n), tower(n + 1)])
}

fn archive_active(n: usize, payload: Expr) -> Expr {
    app(app(tower(n), payload.clone()), app(tower(n + 1), payload))
}

fn zero_endpoint_parts(payload: &Expr) -> (Expr, Expr, Expr, Expr) {
    let seed = app(tower(1), payload.clone());
    let tail = apply(payload.clone(), [app(b(), payload.clone()), seed.clone()]);
    let event = apply(payload.clone(), [seed.clone(), tail.clone()]);
    let endpoint = app(app(seed.clone(), tail.clone()), event.clone());
    (seed, tail, event, endpoint)
}

fn archive_payload(k: usize, frame_level: usize, seed: Expr) -> Expr {
    app(
        app(tower(k), app(Expr::S, archive_frame(frame_level))),
        seed,
    )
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

    let mut positive_relays = 0;
    let mut positive_followups = 0;
    for outer in 1..=MAX_LEVEL {
        for next in 0..=3 {
            let continuation = archive_frame(next);
            let step = app(Expr::S, continuation.clone());
            let seed = app(tower(outer + 1), step.clone());
            let payload = app(app(tower(outer - 1), step), seed.clone());
            let recursive_arg = app(seed, payload.clone());
            let actual = reduce_exactly(
                app(
                    archive_invoke(outer, continuation),
                    passive_register.clone(),
                ),
                5,
            );
            let expected = apply(
                archive_active(next, payload.clone()),
                [recursive_arg.clone(), passive_register.clone()],
            );
            assert_eq!(actual, expected, "positive relay outer={outer} next={next}");
            assert_eq!(occurrences(&actual, 1), 1);
            let next_result;
            let next_steps;
            if next == 0 {
                let second_seed = app(tower(1), payload.clone());
                let second_tail = apply(
                    payload.clone(),
                    [app(b(), payload.clone()), second_seed.clone()],
                );
                next_result = app(
                    app(second_seed.clone(), second_tail.clone()),
                    app(app(payload.clone(), second_seed), second_tail),
                );
                next_steps = 5;
            } else {
                let second_seed = app(tower(next + 1), payload.clone());
                let second_predecessor =
                    app(app(tower(next - 1), payload.clone()), second_seed.clone());
                next_result = app(app(payload.clone(), second_seed), second_predecessor);
                next_steps = 2;
            }
            let expected_followup = apply(
                next_result,
                [recursive_arg.clone(), passive_register.clone()],
            );
            let actual_followup = reduce_exactly(actual.clone(), next_steps);
            assert_eq!(
                actual_followup, expected_followup,
                "positive relay follow-up outer={outer} next={next}"
            );
            assert_eq!(occurrences(&actual_followup, 1), 1);
            positive_relays += 1;
            positive_followups += 1;
        }
    }

    let mut zero_relays = 0;
    let mut zero_followups = 0;
    for next in 0..=3 {
        let continuation = archive_frame(next);
        let step = app(Expr::S, continuation.clone());
        let seed = app(tower(1), step.clone());
        let tail = apply(step.clone(), [app(b(), step.clone()), seed.clone()]);
        let payload = app(app(tower(0), step.clone()), tail.clone());
        let recursive_arg = app(tail.clone(), payload.clone());
        let copied_tail = app(app(step, seed), tail);
        let actual = reduce_exactly(
            app(archive_invoke(0, continuation), passive_register.clone()),
            10,
        );
        let expected = apply(
            archive_active(next, payload.clone()),
            [
                recursive_arg.clone(),
                copied_tail.clone(),
                passive_register.clone(),
            ],
        );
        assert_eq!(actual, expected, "zero relay next={next}");
        assert_eq!(occurrences(&actual, 1), 1);
        let second_result;
        let second_steps;
        if next == 0 {
            let second_seed = app(tower(1), payload.clone());
            let second_tail = apply(
                payload.clone(),
                [app(b(), payload.clone()), second_seed.clone()],
            );
            second_result = app(
                app(second_seed.clone(), second_tail.clone()),
                app(app(payload.clone(), second_seed), second_tail),
            );
            second_steps = 5;
        } else {
            let second_seed = app(tower(next + 1), payload.clone());
            let second_predecessor =
                app(app(tower(next - 1), payload.clone()), second_seed.clone());
            second_result = app(app(payload.clone(), second_seed), second_predecessor);
            second_steps = 2;
        }
        let expected_followup = apply(
            second_result,
            [
                recursive_arg.clone(),
                copied_tail.clone(),
                passive_register.clone(),
            ],
        );
        let actual_followup = reduce_exactly(actual.clone(), second_steps);
        assert_eq!(
            actual_followup, expected_followup,
            "zero relay follow-up next={next}"
        );
        assert_eq!(occurrences(&actual_followup, 1), 1);
        zero_relays += 1;
        zero_followups += 1;
    }
    println!(
        "archive_continuation_relays\tpositive={positive_relays}\tzero={zero_relays}\tpositive_followup={positive_followups}\tzero_followup={zero_followups}\tregister_occurrences=1"
    );

    let mut positive_decrements = 0;
    for frame_level in 1..=4 {
        for k in 1..=3 {
            let seed = Expr::Var(2);
            let current = archive_payload(k + 1, frame_level, seed.clone());
            let predecessor = archive_payload(k, frame_level, seed.clone());
            let outer_seed = app(tower(frame_level + 1), current.clone());
            let outer_predecessor = app(
                app(tower(frame_level - 1), current.clone()),
                outer_seed.clone(),
            );
            let history = [
                app(seed, predecessor.clone()),
                outer_seed,
                outer_predecessor,
            ];
            let expected = apply(
                archive_active(frame_level, predecessor),
                history.into_iter().chain([passive_register.clone()]),
            );
            let actual = reduce_exactly(
                apply(
                    archive_active(frame_level, current),
                    [passive_register.clone()],
                ),
                6,
            );
            assert_eq!(
                actual, expected,
                "positive payload decrement q={frame_level} k={k}"
            );
            assert_eq!(occurrences(&actual, 1), 1);
            positive_decrements += 1;
        }
    }

    let mut zero_decrements = 0;
    for k in 1..=4 {
        let seed = Expr::Var(2);
        let current = archive_payload(k + 1, 0, seed.clone());
        let predecessor = archive_payload(k, 0, seed.clone());
        let outer_seed = app(tower(1), current.clone());
        let tail = app(
            app(current.clone(), app(b(), current.clone())),
            outer_seed.clone(),
        );
        let outer_predecessor = app(app(tower(0), current.clone()), tail.clone());
        let selected = app(app(current.clone(), outer_seed), tail.clone());
        let history = [
            app(seed, predecessor.clone()),
            tail,
            outer_predecessor,
            selected,
        ];
        let expected = apply(
            archive_active(0, predecessor),
            history.into_iter().chain([passive_register.clone()]),
        );
        let actual = reduce_exactly(
            apply(archive_active(0, current), [passive_register.clone()]),
            11,
        );
        assert_eq!(actual, expected, "zero payload decrement k={k}");
        assert_eq!(occurrences(&actual, 1), 1);
        zero_decrements += 1;
    }
    println!(
        "archive_payload_decrements\tpositive={positive_decrements}\tpositive_lo_steps=6\tzero={zero_decrements}\tzero_lo_steps=11\tregister_occurrences=1"
    );

    let mut zero_frame_handoffs = 0;
    let mut zero_level_tail_relays = 0;
    let mut positive_level_relays = 0;
    for outer_level in 1..=4 {
        for frame_level in 0..=3 {
            for next_level in 0..=3 {
                let seed = archive_frame(next_level);
                let payload = archive_payload(0, frame_level, seed.clone());
                let outer_seed = app(tower(outer_level + 1), payload.clone());
                let outer_predecessor = app(
                    app(tower(outer_level - 1), payload.clone()),
                    outer_seed.clone(),
                );
                let step = app(Expr::S, archive_frame(frame_level));
                let tail = apply(step.clone(), [app(b(), step.clone()), seed]);
                let pending = apply(step, [archive_frame(next_level), tail.clone()]);
                let expected = apply(
                    archive_active(next_level, tail.clone()),
                    [
                        pending.clone(),
                        outer_seed.clone(),
                        outer_predecessor.clone(),
                        passive_register.clone(),
                    ],
                );
                let actual = reduce_exactly(
                    apply(
                        archive_active(outer_level, payload),
                        [passive_register.clone()],
                    ),
                    8,
                );
                assert_eq!(
                    actual, expected,
                    "zero frame handoff outer={outer_level} inner={frame_level} next={next_level}"
                );
                assert_eq!(occurrences(&actual, 1), 1);

                let followup_expected;
                let followup_steps;
                if next_level == 0 {
                    let second_seed = app(tower(1), tail.clone());
                    let second_tail =
                        apply(tail.clone(), [app(b(), tail.clone()), second_seed.clone()]);
                    let second_event =
                        apply(tail.clone(), [second_seed.clone(), second_tail.clone()]);
                    let second_predecessor = apply(tower(0), [tail.clone(), second_tail.clone()]);
                    let copied_tail = app(
                        app(b(), app(Expr::S, archive_frame(frame_level))),
                        archive_frame(0),
                    );
                    let second_result = apply(
                        archive_active(frame_level, archive_frame(0)),
                        [copied_tail, second_tail, second_predecessor, second_event],
                    );
                    followup_expected = apply(
                        second_result,
                        [
                            pending,
                            outer_seed,
                            outer_predecessor,
                            passive_register.clone(),
                        ],
                    );
                    followup_steps = 9;
                    zero_level_tail_relays += 1;
                } else {
                    let step = app(Expr::S, archive_frame(frame_level));
                    let copied_tail = app(app(b(), step), archive_frame(next_level));
                    let next_outer_seed = app(tower(next_level + 1), tail.clone());
                    let next_outer_predecessor = app(
                        app(tower(next_level - 1), tail.clone()),
                        next_outer_seed.clone(),
                    );
                    followup_expected = apply(
                        archive_active(frame_level, archive_frame(next_level)),
                        [
                            copied_tail,
                            next_outer_seed,
                            next_outer_predecessor,
                            pending,
                            outer_seed,
                            outer_predecessor,
                            passive_register.clone(),
                        ],
                    );
                    followup_steps = 4;
                    positive_level_relays += 1;
                }
                let followup = reduce_exactly(actual.clone(), followup_steps);
                assert_eq!(
                    followup, followup_expected,
                    "handoff tail follow-up outer={outer_level} inner={frame_level} next={next_level}"
                );
                assert_eq!(occurrences(&followup, 1), 1);
                zero_frame_handoffs += 1;
            }
        }
    }
    println!(
        "archive_zero_frame_handoff\tcases={zero_frame_handoffs}\tlo_steps=8\tzero_level_tail_relays={zero_level_tail_relays}\tzero_relay_lo_steps=9\tpositive_level_relays={positive_level_relays}\tpositive_relay_lo_steps=4\tregister_occurrences=1"
    );

    let mut second_dispatches = 0;
    for level in 0..=8 {
        let frame = archive_frame(0);
        let payload = app(tower(level + 2), frame.clone());
        let predecessor = apply(app(tower(level), frame.clone()), [payload.clone()]);
        let zero_seed = app(tower(1), payload.clone());
        let zero_tail = apply(
            payload.clone(),
            [app(b(), payload.clone()), zero_seed.clone()],
        );
        let event = apply(payload.clone(), [zero_seed.clone(), zero_tail.clone()]);
        let expected = apply(
            app(zero_seed, zero_tail),
            [event, predecessor, passive_register.clone()],
        );
        let actual = reduce_exactly(
            apply(archive_active(level + 1, frame), [passive_register.clone()]),
            8,
        );
        assert_eq!(actual, expected, "second dispatch level={}", level + 1);
        assert_eq!(spine_arity(&actual), 7);
        assert_eq!(occurrences(&actual, 1), 1);
        second_dispatches += 1;
    }
    println!(
        "archive_positive_frame_second_dispatch\tcases={second_dispatches}\tlo_steps=8\tcore_endpoint_spine_arity=5\twith_predecessor_and_marker_spine_arity=7\tframe_spine_arity=2\tregister_occurrences=1"
    );

    let mut endpoint_shifts = 0;
    for level in 0..=8 {
        let frame = archive_frame(0);
        let payload = app(tower(level + 2), frame.clone());
        let seed = app(tower(1), payload.clone());
        let tail = apply(payload.clone(), [app(b(), payload.clone()), seed.clone()]);
        let event = apply(payload.clone(), [seed.clone(), tail.clone()]);
        let intermediate = apply(app(tower(0), payload.clone()), [tail.clone()]);
        let next_predecessor = apply(app(tower(level + 1), frame), [tail.clone()]);
        let next_seed = app(tower(1), tail.clone());
        let next_tail = apply(tail.clone(), [app(b(), tail.clone()), next_seed.clone()]);
        let next_event = apply(tail.clone(), [next_seed.clone(), next_tail.clone()]);
        let expected = apply(
            app(app(next_seed, next_tail), next_event),
            [
                next_predecessor,
                intermediate,
                event.clone(),
                passive_register.clone(),
            ],
        );
        let actual = reduce_exactly(
            apply(app(app(seed, tail), event), [passive_register.clone()]),
            10,
        );
        assert_eq!(actual, expected, "endpoint shift level={}", level + 1);
        assert_eq!(occurrences(&actual, 1), 1);
        endpoint_shifts += 1;
    }
    println!(
        "archive_zero_endpoint_shift\tcases={endpoint_shifts}\tlo_steps=10\tnew_payload=prior_zero_tail\tretained_history_terms=3\tregister_occurrences=1"
    );

    let mut nested_endpoint_shifts = 0;
    for level in 0..=3 {
        let frame = archive_frame(0);
        let payload = app(tower(level + 2), frame.clone());
        let (seed1, tail1, event1, _) = zero_endpoint_parts(&payload);
        let intermediate1 = apply(app(tower(0), payload.clone()), [tail1.clone()]);
        let predecessor1 = apply(app(tower(level + 1), frame), [tail1.clone()]);
        let first_history = [predecessor1, intermediate1, event1.clone()];

        let first_arg = app(b(), payload.clone());
        let (_, retained_tail, retained_event, _) = zero_endpoint_parts(&tail1);
        let retained_intermediate = apply(app(tower(0), tail1.clone()), [retained_tail.clone()]);
        let (_, _, _, endpoint2) = zero_endpoint_parts(&first_arg);
        let predecessor2 = apply(app(tower(level + 1), archive_frame(0)), [first_arg.clone()]);
        let expected_history = [
            predecessor2,
            seed1,
            retained_tail,
            retained_intermediate,
            retained_event,
            first_history[0].clone(),
            first_history[1].clone(),
            first_history[2].clone(),
            passive_register.clone(),
        ];
        let start = apply(zero_endpoint_parts(&payload).3, [passive_register.clone()]);
        let expected_first = apply(
            zero_endpoint_parts(&tail1).3,
            first_history
                .iter()
                .cloned()
                .chain([passive_register.clone()]),
        );
        let actual_first = reduce_exactly(start.clone(), 10);
        assert_eq!(
            actual_first, expected_first,
            "first endpoint shift level={level}"
        );

        let expected = apply(endpoint2, expected_history.clone());
        let actual = reduce_exactly(actual_first, 10);
        if actual != expected {
            panic!(
                "nested endpoint mismatch level={level} actual_leaves={} expected_leaves={} actual_spine={:?} expected_spine={:?} actual_register={} expected_register={}",
                leaves(&actual), leaves(&expected),
                spine_argument_leaf_counts(&actual),
                spine_argument_leaf_counts(&expected),
                occurrences(&actual, 1), occurrences(&expected, 1),
            );
        }
        assert_eq!(
            reduce_exactly(start, 20),
            expected,
            "20-step shift level={level}"
        );
        assert_eq!(occurrences(&actual, 1), 1);

        let (_, tail_q, event_q, _) = zero_endpoint_parts(&first_arg);
        let middle_q = apply(app(tower(0), first_arg.clone()), [tail_q.clone()]);
        let copied_middle = app(app(payload.clone(), tail_q.clone()), middle_q.clone());
        let core_four = apply(
            tail_q.clone(),
            [middle_q.clone(), copied_middle.clone(), event_q.clone()],
        );
        let expected_four = apply(core_four, expected_history.clone());
        let after_four = reduce_exactly(actual, 4);
        assert_eq!(
            after_four, expected_four,
            "four-step BP endpoint level={level}"
        );
        println!(
            "archive_endpoint_to_BP\tlevel={level}\tpost_20_steps_leaves={}\tpost_24_steps_leaves={}\tpost_24_spine={}\tregister_occurrences={}",
            leaves(&expected),
            leaves(&after_four),
            spine_arity(&after_four),
            occurrences(&after_four, 1),
        );
        if level == 0 {
            let mut probe = after_four;
            let mut prior_states = Vec::new();
            let mut first_exact_repeat = None;
            let mut all_redexes_on_left_spine = true;
            let mut maximum_redex_depth = 0usize;
            let mut labels: Vec<(&str, &Expr)> = vec![
                ("P", &payload),
                ("Q", &first_arg),
                ("R", &tail_q),
                ("M", &middle_q),
                ("C", &copied_middle),
                ("E", &event_q),
            ];
            labels.extend(expected_history.iter().enumerate().map(|(i, term)| {
                (
                    match i {
                        0 => "h0",
                        1 => "h1",
                        2 => "h2",
                        3 => "h3",
                        4 => "h4",
                        5 => "h5",
                        6 => "h6",
                        7 => "h7",
                        _ => "h8",
                    },
                    term,
                )
            }));
            for offset in 0..=128 {
                let node_count = leaves(&probe);
                if let Some(first) = prior_states.iter().position(|old| old == &probe) {
                    first_exact_repeat.get_or_insert((first, offset));
                }
                println!(
                    "archive_BP_followup\tstep={offset}\tleaves={node_count}\tspine={}\tregister_occurrences={}",
                    spine_arity(&probe),
                    occurrences(&probe, 1),
                );
                if offset == 128 || node_count > 250_000 {
                    println!(
                        "archive_BP_orbit_summary\tsteps={offset}\tsampled_states={}\tfirst_exact_state_repeat={first_exact_repeat:?}\tall_redexes_on_left_spine={all_redexes_on_left_spine}\tmaximum_redex_depth={maximum_redex_depth}\tleaf_cap_hit={}",
                        prior_states.len() + 1,
                        node_count > 250_000,
                    );
                    if offset == 12 || offset == 128 {
                        println!(
                            "archive_BP_after{offset}\tspine_args={:?}\tterm={}",
                            spine_argument_leaf_counts(&probe),
                            pretty_labeled(&probe, &labels, 18),
                        );
                        for (index, argument) in spine_arguments(&probe).iter().enumerate() {
                            println!(
                                "archive_BP_after{offset}_arg\tindex={index}\tleaves={}\tshape={}",
                                leaves(argument),
                                pretty_labeled(argument, &labels, 5),
                            );
                        }
                    }
                    break;
                }
                prior_states.push(probe.clone());
                let (next, address) =
                    lo_step_with_address(&probe).expect("expected follow-up LO contraction");
                let redex_args = root_redex_argument_leaf_counts(at_address(&probe, &address))
                    .expect("selected address points to an S redex");
                println!(
                    "archive_BP_address\tstep={offset}\taddress={address}\tredex_arg_leaves={},{},{}\tspine_args={:?}",
                    redex_args.0,
                    redex_args.1,
                    redex_args.2,
                    spine_argument_leaf_counts(&probe),
                );
                all_redexes_on_left_spine &= address.chars().all(|side| side == 'L');
                maximum_redex_depth = maximum_redex_depth.max(address.len());
                probe = next;
            }
        }
        nested_endpoint_shifts += 1;
    }
    println!(
        "archive_nested_endpoint_shift\tcases={nested_endpoint_shifts}\tcomposed_lo_steps=20\tnew_payload=B_P\tregister_occurrences=1"
    );
}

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

fn encode(term: &Expr) -> String {
    match term {
        Expr::S => "S".to_owned(),
        Expr::Var(variable) => format!("x{variable}"),
        Expr::App(left, right) => format!("({}{})", encode(left), encode(right)),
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

fn pure_s_trees(leaves: usize) -> Vec<Expr> {
    if leaves == 1 {
        return vec![Expr::S];
    }
    let mut out = Vec::new();
    for left_leaves in 1..leaves {
        for left in pure_s_trees(left_leaves) {
            for right in pure_s_trees(leaves - left_leaves) {
                out.push(app(left.clone(), right));
            }
        }
    }
    out
}

fn reduce_until_active_tail(
    mut term: Expr,
    step_cap: usize,
    leaf_cap: usize,
    tail_id: u8,
) -> Option<(usize, Expr)> {
    for steps in 0..=step_cap {
        if head_variable(&term) == Some(tail_id) {
            return Some((steps, term));
        }
        if steps == step_cap {
            return None;
        }
        let next = head_step(&term)?;
        if leaves(&next) > leaf_cap {
            return None;
        }
        term = next;
    }
    None
}

fn queue_suffix(term: &Expr, step: &Expr, tail_id: u8) -> Option<Vec<Expr>> {
    if head_variable(term) != Some(tail_id) {
        return None;
    }
    let args = spine_args(term);
    if args.first().copied() != Some(step) {
        return None;
    }
    Some(args.iter().skip(1).map(|arg| (*arg).clone()).collect())
}

fn replace_variable(term: &Expr, needle: u8, replacement: &Expr) -> Expr {
    match term {
        Expr::S => Expr::S,
        Expr::Var(variable) if *variable == needle => replacement.clone(),
        Expr::Var(variable) => Expr::Var(*variable),
        Expr::App(left, right) => app(
            replace_variable(left, needle, replacement),
            replace_variable(right, needle, replacement),
        ),
    }
}

fn reduce_to_any_head_variable(
    mut term: Expr,
    step_cap: usize,
    leaf_cap: usize,
) -> Option<(usize, u8, Expr)> {
    for steps in 0..=step_cap {
        if let Some(variable) = head_variable(&term) {
            return Some((steps, variable, term));
        }
        if steps == step_cap {
            return None;
        }
        let next = head_step(&term)?;
        if leaves(&next) > leaf_cap {
            return None;
        }
        term = next;
    }
    None
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ContextProbe {
    NewTailActive,
    OldTagReplayed,
    OldTailActive,
    OtherHead(u8),
    Inconclusive,
}

fn probe_context_tag(context: &Expr, step: &Expr) -> ContextProbe {
    const OLD_TAG: u8 = 30;
    const OLD_TAIL: u8 = 31;
    const NEW_TAIL: u8 = 32;
    const INNER_STEPS: usize = 16;
    const LEAF_CAP: usize = 50_000;
    let old_cell = queue_cell(Expr::Var(OLD_TAG), Expr::Var(OLD_TAIL));
    let context = replace_variable(context, 20, &old_cell);
    let input = app(queue_cell(context, Expr::Var(NEW_TAIL)), step.clone());
    let Some(after_cell) = head_step(&input) else {
        return ContextProbe::Inconclusive;
    };
    let Some((_, head, residual)) = reduce_to_any_head_variable(after_cell, INNER_STEPS, LEAF_CAP)
    else {
        return ContextProbe::Inconclusive;
    };
    match head {
        OLD_TAG => ContextProbe::OldTagReplayed,
        OLD_TAIL => ContextProbe::OldTailActive,
        NEW_TAIL if queue_suffix(&residual, step, NEW_TAIL).is_some() => {
            ContextProbe::NewTailActive
        }
        other => ContextProbe::OtherHead(other),
    }
}

/// Search only the queue-step interface over small pure-S step terms. This is
/// not an unrestricted leaf frontier: the two verified tags and cell contract
/// stay fixed, and the acceptance condition requires an active tail plus a
/// distinct retained branch suffix.
fn screen_queue_steps() {
    const MAX_STEP_LEAVES: usize = 9;
    const MAX_STEPS: usize = 64;
    const MAX_TERM_LEAVES: usize = 20_000;
    const TAIL: u8 = 20;
    const CONTEXT: u8 = 21;
    let tail = Expr::Var(TAIL);
    let mut candidates = 0usize;
    let mut active_both = 0usize;
    let mut distinct_suffixes = Vec::new();
    let mut context_probes = 0usize;
    let mut old_tag_replays = 0usize;
    let mut old_tail_heads = 0usize;
    let mut new_tail_heads = 0usize;
    let mut inconclusive_probes = 0usize;
    let mut independent_appender_steps = Vec::new();
    let tags = [tower(0), tower(1)];

    for leaf_bound in 1..=MAX_STEP_LEAVES {
        for step in pure_s_trees(leaf_bound) {
            candidates += 1;
            let mut outputs = Vec::new();
            let mut steps_used = Vec::new();
            for tag in &tags {
                let input = app(queue_cell(tag.clone(), tail.clone()), step.clone());
                let Some((steps, output)) =
                    reduce_until_active_tail(input, MAX_STEPS, MAX_TERM_LEAVES, TAIL)
                else {
                    outputs.clear();
                    break;
                };
                let Some(suffix) = queue_suffix(&output, &step, TAIL) else {
                    outputs.clear();
                    break;
                };
                outputs.push(suffix);
                steps_used.push(steps);
            }
            if outputs.len() != 2 {
                continue;
            }
            active_both += 1;
            if outputs[0].is_empty() || outputs[1].is_empty() {
                continue;
            }
            let y = app(tail.clone(), step.clone());
            let signature0 = outputs[0]
                .iter()
                .map(|term| abstract_subterm(term, &y, CONTEXT))
                .collect::<Vec<_>>();
            let signature1 = outputs[1]
                .iter()
                .map(|term| abstract_subterm(term, &y, CONTEXT))
                .collect::<Vec<_>>();
            if signature0 != signature1 {
                let replay0 = outputs[0]
                    .iter()
                    .filter(|term| spine_head(term) == &y)
                    .count();
                let replay1 = outputs[1]
                    .iter()
                    .filter(|term| spine_head(term) == &y)
                    .count();
                distinct_suffixes.push((
                    leaf_bound,
                    step.clone(),
                    steps_used.clone(),
                    outputs[0].len(),
                    outputs[1].len(),
                    replay0,
                    replay1,
                ));
                let mut all_contexts_append_independently = true;
                for context in outputs.iter().flatten() {
                    context_probes += 1;
                    match probe_context_tag(context, &step) {
                        ContextProbe::NewTailActive => new_tail_heads += 1,
                        ContextProbe::OldTagReplayed => {
                            old_tag_replays += 1;
                            all_contexts_append_independently = false;
                        }
                        ContextProbe::OldTailActive => {
                            old_tail_heads += 1;
                            all_contexts_append_independently = false;
                        }
                        ContextProbe::OtherHead(_) => {
                            all_contexts_append_independently = false;
                        }
                        ContextProbe::Inconclusive => {
                            inconclusive_probes += 1;
                            all_contexts_append_independently = false;
                        }
                    }
                }
                if all_contexts_append_independently {
                    independent_appender_steps.push((leaf_bound, step.clone()));
                }
                if leaf_bound == 3 {
                    let sig0 = signature0.iter().map(encode).collect::<Vec<_>>();
                    let sig1 = signature1.iter().map(encode).collect::<Vec<_>>();
                    println!(
                        "queue-step-search candidate step={} paths={steps_used:?} zero={sig0:?} positive={sig1:?}",
                        encode(&step)
                    );
                    let old_tag = Expr::Var(30);
                    let old_tail = Expr::Var(31);
                    let new_tail = Expr::Var(32);
                    let old_cell = queue_cell(old_tag, old_tail);
                    for (branch, suffix) in outputs.iter().enumerate() {
                        for (index, context) in suffix.iter().enumerate() {
                            let context = replace_variable(context, TAIL, &old_cell);
                            let input = app(queue_cell(context, new_tail.clone()), step.clone());
                            let first =
                                head_step(&input).expect("probe queue cell should contract");
                            match reduce_to_any_head_variable(first, 16, 50_000) {
                                Some((steps, head, residual)) => println!(
                                    "queue-step-probe branch={branch} suffix={index} head_var={head} inner_steps={steps} oldtail_copies={} newtail_copies={} residual_leaves={}",
                                    variable_occurrences(&residual, 31),
                                    variable_occurrences(&residual, 32),
                                    leaves(&residual),
                                ),
                                None => println!(
                                    "queue-step-probe branch={branch} suffix={index} no_head_variable_within_16_steps_or_50000_leaves"
                                ),
                            }
                        }
                    }
                }
            }
        }
        println!(
            "queue-step-search leaf_bound={leaf_bound} candidates={candidates} both_active={active_both} distinct_suffixes={}",
            distinct_suffixes.len()
        );
    }
    println!(
        "queue-step-search summary candidates={candidates} both_active={active_both} distinct_suffixes={} bounds=steps:{MAX_STEPS},leaves:{MAX_TERM_LEAVES}",
        distinct_suffixes.len()
    );
    println!(
        "queue-step-appender-probe contexts={context_probes} new_tail_active={new_tail_heads} old_tag_replayed={old_tag_replays} old_tail_active={old_tail_heads} inconclusive={inconclusive_probes} all_contexts_independent_candidates={} bounds=inner_steps:16,leaves:50000",
        independent_appender_steps.len()
    );
    for (leaf_bound, step) in independent_appender_steps.iter().take(12) {
        println!(
            "  independent_appender_step leaves={leaf_bound} step={}",
            encode(step)
        );
    }
    for (leaf_bound, step, steps, zero_suffix, positive_suffix, replay0, replay1) in
        distinct_suffixes.iter().take(12)
    {
        println!(
            "  leaves={leaf_bound} step={} path_steps={steps:?} suffixes={zero_suffix}/{positive_suffix} direct_replay={replay0}/{replay1}",
            encode(step)
        );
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

    // Check active-cursor deletion for every binary two-cell queue word. The
    // generated arguments stay behind the active tail until End is reached.
    for first_tag in 0..=1 {
        for second_tag in 0..=1 {
            let first = if first_tag == 0 { tower(0) } else { tower(1) };
            let second = if second_tag == 0 { tower(0) } else { tower(1) };
            let queue = queue_cell(first, queue_cell(second, end.clone()));
            let input = app(queue, step.clone());
            let (steps, head, output) = reduce_to_any_head_variable(input, 64, 50_000)
                .unwrap_or_else(|| {
                    panic!("two-cell queue {first_tag}{second_tag} did not reach a variable head")
                });
            assert_eq!(head, 9, "two-cell queue did not advance to End");
            let suffix = queue_suffix(&output, &step, 9)
                .expect("End must remain active under the original step");
            let expected_steps =
                (if first_tag == 0 { 6 } else { 15 }) + (if second_tag == 0 { 6 } else { 15 });
            assert_eq!(steps, expected_steps, "unexpected cursor macro length");
            println!(
                "active-cursor word={first_tag}{second_tag} steps={steps} retained_suffix_terms={} final_leaves={}",
                suffix.len(),
                leaves(&output)
            );
        }
    }
    println!("b03_tower_queue_step: exact candidate trace passed (not a full CTS step)");
    screen_queue_steps();
}

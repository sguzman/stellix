//! Bounded synthesis of pure-S selectors for the Zachos tower zero test.
//!
//! Search all closed S-tree shapes up to MAX_S_LEAVES for D such that
//! D T_0 K0 K1 and D T_1 K0 K1 reach different variable-headed head normal
//! forms. A budget result is inconclusive; it is never counted as a failure.

#[derive(Clone, Debug, Eq, PartialEq)]
enum Expr {
    S,
    Var(u8),
    App(Box<Expr>, Box<Expr>),
}

fn app(left: Expr, right: Expr) -> Expr {
    Expr::App(Box::new(left), Box::new(right))
}

fn tower(n: usize) -> Expr {
    let b = app(Expr::S, Expr::S);
    let a = app(app(Expr::S, b.clone()), b.clone());
    let mut t = a;
    for _ in 0..n {
        t = app(b.clone(), t);
    }
    t
}

fn s_trees(leaves: usize) -> Vec<Expr> {
    if leaves == 1 {
        return vec![Expr::S];
    }
    let mut out = Vec::new();
    for left_leaves in 1..leaves {
        for left in s_trees(left_leaves) {
            for right in s_trees(leaves - left_leaves) {
                out.push(app(left.clone(), right));
            }
        }
    }
    out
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

/// Contract only along the active left spine (normal-order head reduction).
fn head_step(term: &Expr) -> Option<Expr> {
    if let Some(next) = root_contract(term) {
        return Some(next);
    }
    let Expr::App(left, right) = term else {
        return None;
    };
    head_step(left).map(|next_left| app(next_left, (**right).clone()))
}

fn head_variable(term: &Expr) -> Option<u8> {
    let mut current = term;
    while let Expr::App(left, _) = current {
        current = left;
    }
    match current {
        Expr::Var(variable) => Some(*variable),
        Expr::S | Expr::App(_, _) => None,
    }
}

fn capped_leaves(term: &Expr, cap: usize) -> Option<usize> {
    match term {
        Expr::S | Expr::Var(_) => Some(1),
        Expr::App(left, right) => {
            let l = capped_leaves(left, cap)?;
            let r = capped_leaves(right, cap.saturating_sub(l))?;
            let total = l.checked_add(r)?;
            (total <= cap).then_some(total)
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum End {
    Head(u8),
    Stuck,
    Budget,
}

fn reduce_head(mut term: Expr, max_steps: usize, max_leaves: usize) -> End {
    for _ in 0..max_steps {
        if let Some(variable) = head_variable(&term) {
            return End::Head(variable);
        }
        let Some(next) = head_step(&term) else {
            return End::Stuck;
        };
        if capped_leaves(&next, max_leaves).is_none() {
            return End::Budget;
        }
        term = next;
    }
    End::Budget
}

fn reduce_head_trace(mut term: Expr, max_steps: usize, max_leaves: usize) -> (End, Vec<Expr>) {
    let mut trace = vec![term.clone()];
    for _ in 0..max_steps {
        if let Some(variable) = head_variable(&term) {
            return (End::Head(variable), trace);
        }
        let Some(next) = head_step(&term) else {
            return (End::Stuck, trace);
        };
        if capped_leaves(&next, max_leaves).is_none() {
            return (End::Budget, trace);
        }
        term = next;
        trace.push(term.clone());
    }
    (End::Budget, trace)
}

fn apply_dispatch(dispatch: &Expr, counter: Expr) -> Expr {
    apply_dispatch_with(dispatch, counter, Expr::Var(0), Expr::Var(1))
}

fn apply_dispatch_with(dispatch: &Expr, counter: Expr, zero: Expr, positive: Expr) -> Expr {
    app(app(app(dispatch.clone(), counter), zero), positive)
}

fn spine_arity(term: &Expr) -> usize {
    let mut current = term;
    let mut arity = 0;
    while let Expr::App(left, _) = current {
        arity += 1;
        current = left;
    }
    arity
}

fn variable_occurrences(term: &Expr, variable: u8) -> usize {
    match term {
        Expr::S => 0,
        Expr::Var(found) => usize::from(*found == variable),
        Expr::App(left, right) => {
            variable_occurrences(left, variable) + variable_occurrences(right, variable)
        }
    }
}

fn context_trees(leaves: usize) -> Vec<Expr> {
    if leaves == 1 {
        return vec![Expr::S, Expr::Var(2)];
    }
    let mut out = Vec::new();
    for left_leaves in 1..leaves {
        for left in context_trees(left_leaves) {
            for right in context_trees(leaves - left_leaves) {
                out.push(app(left.clone(), right));
            }
        }
    }
    out
}

fn head_is_s(term: &Expr) -> bool {
    let mut current = term;
    while let Expr::App(left, _) = current {
        current = left;
    }
    matches!(current, Expr::S)
}

fn decode_two_rail_frame(term: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::App(inner, right_rail) = term else {
        return None;
    };
    let Expr::App(head, left_rail) = inner.as_ref() else {
        return None;
    };
    if **head != Expr::S {
        return None;
    }
    let Expr::App(left_payload, left_register) = left_rail.as_ref() else {
        return None;
    };
    let Expr::App(right_payload, right_register) = right_rail.as_ref() else {
        return None;
    };
    if **left_register != Expr::Var(2)
        || **right_register != Expr::Var(2)
        || variable_occurrences(left_payload, 2) != 0
        || variable_occurrences(right_payload, 2) != 0
    {
        return None;
    }
    Some((left_payload, right_payload))
}

fn decode_left_register_frame(term: &Expr) -> Option<&Expr> {
    let Expr::App(inner, payload) = term else {
        return None;
    };
    let Expr::App(head, register) = inner.as_ref() else {
        return None;
    };
    if **head != Expr::S || **register != Expr::Var(2) || variable_occurrences(payload, 2) != 0 {
        return None;
    }
    Some(payload)
}

fn leftmost_outermost_step(term: &Expr) -> Option<Expr> {
    if let Some(next) = root_contract(term) {
        return Some(next);
    }
    let Expr::App(left, right) = term else {
        return None;
    };
    if let Some(next_left) = leftmost_outermost_step(left) {
        return Some(app(next_left, (**right).clone()));
    }
    leftmost_outermost_step(right).map(|next_right| app((**left).clone(), next_right))
}

fn framed_body<'a>(term: &'a Expr, expected_register: &Expr) -> Option<&'a Expr> {
    let Expr::App(left, body) = term else {
        return None;
    };
    let Expr::App(head, register) = left.as_ref() else {
        return None;
    };
    if **head == Expr::S && register.as_ref() == expected_register {
        Some(body)
    } else {
        None
    }
}

fn probe_passive_register_frames(dispatch: &Expr) {
    let zero_continuation = Expr::S;
    let positive_continuation = app(Expr::S, Expr::S);
    for register_counter in 0..=2 {
        let register = tower(register_counter);
        for n in 0..=2 {
            let steps = if n == 0 { 8 } else { 4 };
            let body = apply_dispatch_with(
                dispatch,
                tower(n),
                zero_continuation.clone(),
                positive_continuation.clone(),
            );
            let mut frame = app(app(Expr::S, register.clone()), body.clone());
            for _ in 0..steps {
                frame = leftmost_outermost_step(&frame)
                    .expect("framed selector has the expected leftmost-outermost redex");
                assert!(framed_body(&frame, &register).is_some());
            }
            let decoded_body = framed_body(&frame, &register)
                .expect("outer passive frame retains the register term");
            let expected_body = contract_head_n(body, steps, 16_384)
                .expect("head-path control reaches the adapter residual");
            assert_eq!(decoded_body, &expected_body);
            println!(
                "passive_register_frame_counter={register_counter}\tselected_counter={n}\tstrategy=leftmost_outermost\tsteps={steps}\touter_spine_arity={}\tregister_leaves={}\tbody_head_S={}\tbody_leaves={:?}",
                spine_arity(&frame),
                capped_leaves(&register, 16_384).unwrap(),
                head_is_s(decoded_body),
                capped_leaves(decoded_body, 16_384)
            );
        }
    }
}

fn search_register_adapters(dispatch: &Expr) {
    // B01 expands the A02 grammar to multiple marker occurrences while keeping
    // each continuation at most five leaves.
    const MAX_CONTINUATION_LEAVES: usize = 5;
    const MAX_STEPS: usize = 64;
    const MAX_LEAVES: usize = 1_024;
    let candidates: Vec<_> = (1..=MAX_CONTINUATION_LEAVES)
        .flat_map(context_trees)
        .filter(|term| variable_occurrences(term, 2) > 0)
        .collect();
    let mut tested = 0usize;
    let mut hits = 0usize;
    let mut two_rail_hits = 0usize;
    let mut left_register_hits = 0usize;
    for zero in &candidates {
        for positive in &candidates {
            tested += 1;
            let mut outputs = Vec::new();
            let mut valid = true;
            let mut zero_arity = None;
            let mut positive_arity = None;
            let mut two_rail = true;
            let mut left_register = true;
            for n in 0..=2 {
                let (end, trace) = reduce_head_trace(
                    apply_dispatch_with(dispatch, tower(n), zero.clone(), positive.clone()),
                    MAX_STEPS,
                    MAX_LEAVES,
                );
                let residual = trace.last().unwrap();
                two_rail &= end == End::Stuck && decode_two_rail_frame(residual).is_some();
                left_register &=
                    end == End::Stuck && decode_left_register_frame(residual).is_some();
                if end != End::Stuck
                    || !head_is_s(residual)
                    || variable_occurrences(residual, 2) == 0
                {
                    valid = false;
                    break;
                }
                let arity = spine_arity(residual);
                let branch_arity = if n == 0 {
                    &mut zero_arity
                } else {
                    &mut positive_arity
                };
                if branch_arity.is_some_and(|expected| expected != arity) {
                    valid = false;
                    break;
                }
                *branch_arity = Some(arity);
                outputs.push(residual.clone());
            }
            if valid {
                hits += 1;
                if hits <= 8 {
                    println!("register_adapter_hit\tzero={zero:?}\tpositive={positive:?}\tzero_spine_arity={}\tpositive_spine_arity={}", zero_arity.unwrap(), positive_arity.unwrap());
                    for (n, output) in outputs.iter().enumerate() {
                        println!(
                            "  n={n}\thead=S\tspine_arity={}\tregister_copies={}\tleaves={:?}",
                            spine_arity(output),
                            variable_occurrences(output, 2),
                            capped_leaves(output, MAX_LEAVES)
                        );
                    }
                } else if hits == 9 {
                    println!("register_adapter_search\tadditional_shape_hits_suppressed=true");
                }
            }
            if two_rail {
                two_rail_hits += 1;
                if two_rail_hits <= 8 {
                    println!("two_rail_frame_hit\tzero={zero:?}\tpositive={positive:?}");
                }
                for n in 0..=2 {
                    let (_, trace) = reduce_head_trace(
                        apply_dispatch_with(dispatch, tower(n), zero.clone(), positive.clone()),
                        MAX_STEPS,
                        MAX_LEAVES,
                    );
                    let frame = trace.last().unwrap();
                    if two_rail_hits <= 8 {
                        println!(
                            "  n={n}\trails={:?}\tframe={frame:?}",
                            decode_two_rail_frame(frame).unwrap()
                        );
                    }
                }
            }
            if left_register {
                left_register_hits += 1;
                if left_register_hits <= 8 {
                    println!("left_register_frame_hit\tzero={zero:?}\tpositive={positive:?}");
                }
                for n in 0..=2 {
                    let (_, trace) = reduce_head_trace(
                        apply_dispatch_with(dispatch, tower(n), zero.clone(), positive.clone()),
                        MAX_STEPS,
                        MAX_LEAVES,
                    );
                    let frame = trace.last().unwrap();
                    if left_register_hits <= 8 {
                        println!(
                            "  n={n}\tpayload={:?}\tframe={frame:?}",
                            decode_left_register_frame(frame).unwrap()
                        );
                    }
                }
            }
        }
    }
    println!(
        "register_adapter_search_summary\tcontinuations={}\tpairs_tested={tested}\tbranchwise_fixed_arity_hits={hits}\texact_two_rail_frames={two_rail_hits}\texact_left_register_frames={left_register_hits}\tmax_leaves={MAX_CONTINUATION_LEAVES}\tmax_steps={MAX_STEPS}\tterm_leaf_cap={MAX_LEAVES}",
        candidates.len()
    );
}

fn contract_head_n(mut term: Expr, steps: usize, max_leaves: usize) -> Option<Expr> {
    for _ in 0..steps {
        term = head_step(&term)?;
        capped_leaves(&term, max_leaves)?;
    }
    Some(term)
}

fn main() {
    const MAX_S_LEAVES: usize = 12;
    const MAX_HEAD_STEPS: usize = 128;
    const MAX_TERM_LEAVES: usize = 16_384;
    let mut total = 0usize;
    let mut budgets = 0usize;

    for leaves in 1..=MAX_S_LEAVES {
        let candidates = s_trees(leaves);
        for dispatch in &candidates {
            let zero_end = reduce_head(
                apply_dispatch(dispatch, tower(0)),
                MAX_HEAD_STEPS,
                MAX_TERM_LEAVES,
            );
            let positive_end = reduce_head(
                apply_dispatch(dispatch, tower(1)),
                MAX_HEAD_STEPS,
                MAX_TERM_LEAVES,
            );
            total += 1;
            budgets += usize::from(zero_end == End::Budget || positive_end == End::Budget);
            if let (End::Head(zero_head), End::Head(positive_head)) = (zero_end, positive_end) {
                if zero_head != positive_head && zero_head < 2 && positive_head < 2 {
                    println!(
                        "candidate_s_leaves={leaves}\tzero_head=K{zero_head}\tpositive_head=K{positive_head}\tD={dispatch:?}"
                    );
                    for n in 0..=8 {
                        let (end, trace) = reduce_head_trace(
                            apply_dispatch(dispatch, tower(n)),
                            MAX_HEAD_STEPS,
                            MAX_TERM_LEAVES,
                        );
                        println!("trace_counter={n}\tend={end:?}\tsteps={}", trace.len() - 1);
                        for (step, term) in trace.iter().enumerate() {
                            println!("  {step}\t{term:?}");
                        }
                    }
                    let zero_continuation = Expr::S;
                    let positive_continuation = app(Expr::S, Expr::S);
                    for n in 0..=2 {
                        let steps = if n == 0 { 8 } else { 4 };
                        let start = apply_dispatch_with(
                            dispatch,
                            tower(n),
                            zero_continuation.clone(),
                            positive_continuation.clone(),
                        );
                        if let Some(config) = contract_head_n(start, steps, MAX_TERM_LEAVES) {
                            println!(
                                "adapter_counter={n}\tsteps={steps}\thead_spine_arity={}\tleaves={}",
                                spine_arity(&config),
                                capped_leaves(&config, MAX_TERM_LEAVES).unwrap()
                            );
                        } else {
                            println!("adapter_counter={n}\tverdict=stuck_or_budget");
                        }
                    }
                    let register = Expr::Var(2);
                    let zero_with_register = app(Expr::S, register.clone());
                    let positive_with_register = app(app(Expr::S, Expr::S), register.clone());
                    for n in 0..=2 {
                        let (end, trace) = reduce_head_trace(
                            apply_dispatch_with(
                                dispatch,
                                tower(n),
                                zero_with_register.clone(),
                                positive_with_register.clone(),
                            ),
                            MAX_HEAD_STEPS,
                            MAX_TERM_LEAVES,
                        );
                        let residual = trace.last().unwrap();
                        println!(
                            "register_adapter_counter={n}\tend={end:?}\tsteps={}\tspine_arity={}\tregister_copies={}",
                            trace.len() - 1,
                            spine_arity(residual),
                            variable_occurrences(residual, 2)
                        );
                    }
                    for n in 0..=2 {
                        let with_trailing_register = app(
                            apply_dispatch_with(dispatch, tower(n), Expr::S, app(Expr::S, Expr::S)),
                            Expr::Var(2),
                        );
                        let (end, trace) = reduce_head_trace(
                            with_trailing_register,
                            MAX_HEAD_STEPS,
                            MAX_TERM_LEAVES,
                        );
                        let residual = trace.last().unwrap();
                        println!(
                            "trailing_register_counter={n}\tend={end:?}\tsteps={}\tspine_arity={}\tregister_copies={}\tleaves={:?}",
                            trace.len() - 1,
                            spine_arity(residual),
                            variable_occurrences(residual, 2),
                            capped_leaves(residual, MAX_TERM_LEAVES)
                        );
                    }
                    probe_passive_register_frames(dispatch);
                    search_register_adapters(dispatch);
                    return;
                }
            }
        }
        println!(
            "searched_s_leaves={leaves}\tcandidates={}",
            candidates.len()
        );
    }

    println!(
        "no_dispatch_found\tmax_s_leaves={MAX_S_LEAVES}\tcandidates={total}\nbudgeted_candidates={budgets}\tverdict=bounded_inconclusive"
    );
}

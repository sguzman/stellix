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
    let Expr::App(left, z) = term else { return None };
    let Expr::App(left_left, y) = left.as_ref() else { return None };
    let Expr::App(head, x) = left_left.as_ref() else { return None };
    if **head != Expr::S {
        return None;
    }
    Some(app(app((**x).clone(), (**z).clone()), app((**y).clone(), (**z).clone())))
}

/// Contract only along the active left spine (normal-order head reduction).
fn head_step(term: &Expr) -> Option<Expr> {
    if let Some(next) = root_contract(term) {
        return Some(next);
    }
    let Expr::App(left, right) = term else { return None };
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
    for _ in 0..=max_steps {
        if let Some(variable) = head_variable(&term) {
            return End::Head(variable);
        }
        let Some(next) = head_step(&term) else { return End::Stuck };
        if capped_leaves(&next, max_leaves).is_none() {
            return End::Budget;
        }
        term = next;
    }
    End::Budget
}

fn reduce_head_trace(mut term: Expr, max_steps: usize, max_leaves: usize) -> (End, Vec<Expr>) {
    let mut trace = vec![term.clone()];
    for _ in 0..=max_steps {
        if let Some(variable) = head_variable(&term) {
            return (End::Head(variable), trace);
        }
        let Some(next) = head_step(&term) else { return (End::Stuck, trace) };
        if capped_leaves(&next, max_leaves).is_none() {
            return (End::Budget, trace);
        }
        term = next;
        trace.push(term.clone());
    }
    (End::Budget, trace)
}

fn apply_dispatch(dispatch: &Expr, counter: Expr) -> Expr {
    app(app(app(dispatch.clone(), counter), Expr::Var(0)), Expr::Var(1))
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
                    return;
                }
            }
        }
        println!("searched_s_leaves={leaves}\tcandidates={}", candidates.len());
    }

    println!(
        "no_dispatch_found\tmax_s_leaves={MAX_S_LEAVES}\tcandidates={total}\nbudgeted_candidates={budgets}\tverdict=bounded_inconclusive"
    );
}

//! Targeted continuation synthesis around the exact A01 tower selector.
//! Unlike a common post-selector continuation search, this varies the two
//! selector branches independently and looks for a decoded predecessor state.

#[derive(Clone, Debug, Eq, PartialEq)]
enum Expr {
    S,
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

fn trees(leaves: usize) -> Vec<Expr> {
    if leaves == 1 {
        return vec![Expr::S];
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

fn controls(max_leaves: usize) -> Vec<Expr> {
    (1..=max_leaves).flat_map(trees).collect()
}

fn root_contract(term: &Expr) -> Option<Expr> {
    let Expr::App(xyz, z) = term else {
        return None;
    };
    let Expr::App(xy, y) = xyz.as_ref() else {
        return None;
    };
    let Expr::App(head, x) = xy.as_ref() else {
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
        Expr::S => 1,
        Expr::App(left, right) => leaves(left) + leaves(right),
    }
}

fn spine_head(mut term: &Expr) -> &Expr {
    while let Expr::App(left, _) = term {
        term = left;
    }
    term
}

fn spine_args(term: &Expr) -> Vec<&Expr> {
    fn go<'a>(term: &'a Expr, out: &mut Vec<&'a Expr>) {
        if let Expr::App(left, right) = term {
            go(left, out);
            out.push(right);
        }
    }
    let mut args = Vec::new();
    go(term, &mut args);
    args
}

fn dispatch(term: &Expr) -> Option<(Expr, Expr, Expr)> {
    if *spine_head(term) != Expr::S {
        return None;
    }
    let args = spine_args(term);
    (args.len() == 3).then(|| (args[0].clone(), args[1].clone(), args[2].clone()))
}

fn show(term: &Expr) -> String {
    match term {
        Expr::S => "S".to_owned(),
        Expr::App(left, right) => format!("({} {})", show(left), show(right)),
    }
}

fn apply_selector(n: usize, zero: &Expr, positive: &Expr, next: &Expr) -> Expr {
    app(
        app(app(app(Expr::S, tower(n)), zero.clone()), positive.clone()),
        next.clone(),
    )
}

fn find_next_dispatch(mut term: Expr) -> Result<Option<(Expr, Expr, Expr, usize)>, &'static str> {
    const STEP_CAP: usize = 4_096;
    const LEAF_CAP: usize = 131_072;
    for steps in 0..=STEP_CAP {
        if steps > 0 {
            if let Some((counter, first, second)) = dispatch(&term) {
                return Ok(Some((counter, first, second, steps)));
            }
        }
        let Some(next) = lo_step(&term) else {
            return Ok(None);
        };
        if leaves(&next) > LEAF_CAP {
            return Err("leaf-cap");
        }
        term = next;
    }
    Err("step-cap")
}

fn candidate_hit(
    zero: &Expr,
    positive: &Expr,
    next: &Expr,
) -> Result<Option<((Expr, Expr), (Expr, Expr), usize)>, &'static str> {
    let mut zero_pair = None;
    let mut positive_pair = None;
    let mut max_steps = 0;
    for input in 0..=3 {
        let expected = if input == 0 { 0 } else { input - 1 };
        let Some((counter, first, second, steps)) =
            find_next_dispatch(apply_selector(input, zero, positive, next))?
        else {
            return Ok(None);
        };
        if counter != tower(expected) {
            return Ok(None);
        }
        max_steps = max_steps.max(steps);
        let pair = (first, second);
        if input == 0 {
            zero_pair = Some(pair);
        } else if let Some(previous) = &positive_pair {
            if previous != &pair {
                return Ok(None);
            }
        } else {
            positive_pair = Some(pair);
        }
    }
    let (Some(zero_pair), Some(positive_pair)) = (zero_pair, positive_pair) else {
        return Ok(None);
    };
    if zero_pair == positive_pair {
        return Ok(None);
    }
    Ok(Some((zero_pair, positive_pair, max_steps)))
}

fn main() {
    let candidates = controls(3);
    let total = candidates.len().pow(3);
    let mut resolved_nonhits = 0usize;
    let mut unresolved_steps = 0usize;
    let mut unresolved_leaves = 0usize;
    let mut hits = 0usize;
    for zero in &candidates {
        for positive in &candidates {
            for next in &candidates {
                match candidate_hit(zero, positive, next) {
                    Ok(Some((zero_pair, positive_pair, steps))) => {
                        hits += 1;
                        println!(
                            "hit zero={} positive={} next={} zero_state=({}, {}) positive_state=({}, {}) max_steps={steps}",
                            show(zero), show(positive), show(next),
                            show(&zero_pair.0), show(&zero_pair.1),
                            show(&positive_pair.0), show(&positive_pair.1),
                        );
                    }
                    Ok(None) => resolved_nonhits += 1,
                    Err("step-cap") => unresolved_steps += 1,
                    Err("leaf-cap") => unresolved_leaves += 1,
                    Err(other) => panic!("unexpected search result: {other}"),
                }
            }
        }
    }
    println!(
        "a03_branch_specific_selector_controls={} max_control_leaves=3 inputs=0..3 expected_next_counter=T0_or_Tn_minus_1 step_cap=4096 leaf_cap=131072 hits={} resolved_nonhits={} unresolved_step_cap={} unresolved_leaf_cap={}",
        total, hits, resolved_nonhits, unresolved_steps, unresolved_leaves
    );
}

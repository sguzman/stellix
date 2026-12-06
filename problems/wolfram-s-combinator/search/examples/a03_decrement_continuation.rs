//! Small hypothesis-directed A03 search: apply one common continuation to the
//! A02 selector result and look for a normal tagged predecessor configuration.
//! This tests only closed S-tree continuations through six leaves.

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

fn leaves(term: &Expr) -> usize {
    match term {
        Expr::S => 1,
        Expr::App(left, right) => leaves(left) + leaves(right),
    }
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

fn decode_dispatch(term: &Expr) -> Option<(Expr, Expr, Expr)> {
    if !matches!(spine_head(term), Expr::S) {
        return None;
    }
    let args = spine_args(term);
    if args.len() != 3 {
        return None;
    }
    Some((args[0].clone(), args[1].clone(), args[2].clone()))
}

fn show(term: &Expr) -> String {
    match term {
        Expr::S => "S".to_owned(),
        Expr::App(left, right) => format!("({} {})", show(left), show(right)),
    }
}

fn dispatch_then_continue(counter: usize, continuation: &Expr) -> Expr {
    // D = S, zero continuation S, positive continuation S S.
    let selected = app(
        app(
            app(app(Expr::S, tower(counter)), Expr::S),
            app(Expr::S, Expr::S),
        ),
        continuation.clone(),
    );
    selected
}

fn find_next_dispatch(mut term: Expr) -> Result<Option<(Expr, Expr, Expr, usize)>, &'static str> {
    const STEP_CAP: usize = 4_096;
    const LEAF_CAP: usize = 65_536;
    for steps in 0..=STEP_CAP {
        if let Some((counter, first, second)) = decode_dispatch(&term) {
            return Ok(Some((counter, first, second, steps)));
        }
        let Some(next) = leftmost_outermost_step(&term) else {
            return Ok(None);
        };
        if leaves(&next) > LEAF_CAP {
            return Err("leaf-cap");
        }
        term = next;
    }
    Err("step-cap")
}

fn matches_decrement(
    continuation: &Expr,
) -> Result<Option<((Expr, Expr), (Expr, Expr), usize)>, &'static str> {
    let mut zero_pair: Option<(Expr, Expr)> = None;
    let mut positive_pair: Option<(Expr, Expr)> = None;
    let mut max_steps = 0;
    for input in 0..=4 {
        let expected = if input == 0 { 0 } else { input - 1 };
        let Some((counter, first, second, steps)) =
            find_next_dispatch(dispatch_then_continue(input, continuation))?
        else {
            return Ok(None);
        };
        if counter != tower(expected) {
            return Ok(None);
        }
        max_steps = max_steps.max(steps);
        if input == 0 {
            zero_pair = Some((first, second));
        } else if let Some(previous) = &positive_pair {
            if previous != &(first.clone(), second.clone()) {
                return Ok(None);
            }
        } else {
            positive_pair = Some((first, second));
        }
    }
    let (Some((zero_first, zero_second)), Some((positive_first, positive_second))) =
        (zero_pair, positive_pair)
    else {
        return Ok(None);
    };
    if (zero_first.clone(), zero_second.clone())
        != (positive_first.clone(), positive_second.clone())
    {
        Ok(Some((
            (zero_first, zero_second),
            (positive_first, positive_second),
            max_steps,
        )))
    } else {
        Ok(None)
    }
}

fn main() {
    const MAX_CONTINUATION_LEAVES: usize = 6;
    let candidates: Vec<_> = (1..=MAX_CONTINUATION_LEAVES).flat_map(trees).collect();
    let mut hits = 0usize;
    let mut resolved_nonhits = 0usize;
    let mut unresolved_step_cap = 0usize;
    let mut unresolved_leaf_cap = 0usize;
    for continuation in &candidates {
        match matches_decrement(continuation) {
            Ok(Some((zero_pair, positive_pair, steps))) => {
                hits += 1;
                println!(
                    "candidate={} zero_pair=({}, {}) positive_pair=({}, {}) max_steps={}",
                    show(continuation),
                    show(&zero_pair.0),
                    show(&zero_pair.1),
                    show(&positive_pair.0),
                    show(&positive_pair.1),
                    steps
                );
            }
            Ok(None) => resolved_nonhits += 1,
            Err("step-cap") => unresolved_step_cap += 1,
            Err("leaf-cap") => unresolved_leaf_cap += 1,
            Err(_) => unreachable!("only the declared reduction caps can fail"),
        }
    }
    println!(
        "a03_self_dispatch_decrement_candidates={} max_leaves={} inputs=0..4 expected_next_counter=0_or_n_minus_1 step_cap=4096 leaf_cap=65536 exact_branch_pair_hits={hits} resolved_nonhits={resolved_nonhits} unresolved_step_cap={unresolved_step_cap} unresolved_leaf_cap={unresolved_leaf_cap}",
        candidates.len(),
        MAX_CONTINUATION_LEAVES
    );
    let controls = [Expr::S, app(Expr::S, Expr::S), tower(0)];
    for continuation in &controls {
        for input in 0..=2 {
            let expected = if input == 0 { 0 } else { input - 1 };
            match find_next_dispatch(dispatch_then_continue(input, continuation)) {
                Ok(Some((counter, first, second, steps))) => println!(
                    "control_continuation={} input={} next_dispatch_counter={} expected_counter={} next_continuations=({}, {}) steps={steps}",
                    show(continuation), input, show(&counter), show(&tower(expected)), show(&first), show(&second)
                ),
                Ok(None) => println!(
                    "control_continuation={} input={} next_dispatch_not_seen_before_normal_form",
                    show(continuation), input
                ),
                Err(reason) => println!(
                    "control_continuation={} input={} result={reason}",
                    show(continuation),
                    input
                ),
            }
        }
    }
}

fn spine_head(term: &Expr) -> &Expr {
    match term {
        Expr::S => term,
        Expr::App(left, _) => spine_head(left),
    }
}

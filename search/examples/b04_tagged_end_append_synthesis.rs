//! B04 bounded search for a terminal handler E r d carrying one stored tag /
//! program argument d in {T0,T1}, appending one native queue cell from the
//! suffix produced by the A02 T0/T1 macros. A hit is not a recurring machine.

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

fn b() -> Expr {
    app(Expr::S, Expr::S)
}

fn tower_zero() -> Expr {
    let b = b();
    app(app(Expr::S, b.clone()), b)
}

fn tower(n: usize) -> Expr {
    let mut result = tower_zero();
    for _ in 0..n {
        result = app(b(), result);
    }
    result
}

fn trees(leaves: usize) -> Vec<Expr> {
    if leaves == 1 {
        return vec![Expr::S];
    }
    let mut out = Vec::new();
    for left_leaves in 1..leaves {
        for left in trees(left_leaves) {
            for right in trees(leaves - left_leaves) {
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

fn queue_tag_suffix(tag: usize, tail: &Expr, step: &Expr) -> Vec<Expr> {
    let y = app(tail.clone(), step.clone());
    let inner = app(app(step.clone(), app(b(), step.clone())), y.clone());
    let second = app(app(step.clone(), y.clone()), inner.clone());
    if tag == 0 {
        return vec![inner, second];
    }
    let p = apply(tower(0), [step.clone(), y.clone()]);
    let v = app(y, p.clone());
    let seed = app(p, v.clone());
    let outer = app(app(v.clone(), app(b(), v.clone())), seed.clone());
    let outer_second = app(app(v.clone(), seed), outer.clone());
    vec![inner, second, v, outer, outer_second]
}

fn appends_cell(term: &Expr, tag: &Expr, end_tail: &Expr, step: &Expr) -> bool {
    if spine_head(term) != &Expr::S {
        return false;
    }
    let args = spine_args(term);
    args.len() >= 3 && args[0] == tag && args[1] == end_tail && args[2] == step
}

#[derive(Debug)]
enum Outcome {
    Appended {
        tag: usize,
        steps: usize,
        leaves: usize,
    },
    Stopped(StopReason),
}

#[derive(Clone, Copy, Debug)]
enum StopReason {
    StepCap,
    LeafCap,
    Stuck,
}

fn run_handler(
    mut term: Expr,
    end_tail: &Expr,
    step: &Expr,
    step_cap: usize,
    leaf_cap: usize,
) -> Outcome {
    let tags = [tower(0), tower(1)];
    for steps in 0..=step_cap {
        if steps > 0 {
            for (tag_id, tag) in tags.iter().enumerate() {
                if appends_cell(&term, tag, end_tail, step) {
                    return Outcome::Appended {
                        tag: tag_id,
                        steps,
                        leaves: leaves(&term),
                    };
                }
            }
        }
        if steps == step_cap {
            return Outcome::Stopped(StopReason::StepCap);
        }
        let Some(next) = head_step(&term) else {
            return Outcome::Stopped(StopReason::Stuck);
        };
        if leaves(&next) > leaf_cap {
            return Outcome::Stopped(StopReason::LeafCap);
        }
        term = next;
    }
    Outcome::Stopped(StopReason::StepCap)
}

fn main() {
    const MAX_END_LEAVES: usize = 7;
    const STEP_CAP: usize = 64;
    const LEAF_CAP: usize = 50_000;
    const END_MARKER: u8 = 90;
    let step = app(Expr::S, app(Expr::S, tower(0)));
    let marker = Expr::Var(END_MARKER);
    let mut handlers = 0usize;
    let mut both_append = 0usize;
    let mut different_appends = Vec::new();
    let mut branch_appends = 0usize;
    let mut stopped_step_cap = 0usize;
    let mut stopped_leaf_cap = 0usize;
    let mut stopped_stuck = 0usize;

    for bound in 1..=MAX_END_LEAVES {
      for stored_id in 0..=1 {
        let stored = tower(stored_id);
        for end in trees(bound) {
            handlers += 1;
            let end_tail = app(app(end.clone(), marker.clone()), stored.clone());
            let mut results = Vec::new();
            for tag_id in 0..=1 {
                let suffix = queue_tag_suffix(tag_id, &end_tail, &step);
                let start = apply(
                    end_tail.clone(),
                    std::iter::once(step.clone()).chain(suffix),
                );
                results.push(run_handler(start, &end_tail, &step, STEP_CAP, LEAF_CAP));
            }
            for result in &results {
                match result {
                    Outcome::Appended { .. } => branch_appends += 1,
                    Outcome::Stopped(StopReason::StepCap) => stopped_step_cap += 1,
                    Outcome::Stopped(StopReason::LeafCap) => stopped_leaf_cap += 1,
                    Outcome::Stopped(StopReason::Stuck) => stopped_stuck += 1,
                }
            }
            match (&results[0], &results[1]) {
                (Outcome::Appended { tag: first, .. }, Outcome::Appended { tag: second, .. }) => {
                    both_append += 1;
                    if first != second {
                        different_appends.push((bound, end, stored_id, results));
                    }
                }
                _ => {}
            }
        }
      }
        println!(
            "end-handler-search leaf_bound={bound} handlers={handlers} both_append={both_append} branch_distinct={}",
            different_appends.len()
        );
    }
    println!(
        "end-handler-search summary handlers={handlers} both_append={both_append} branch_distinct={} branch_appends={branch_appends} stopped_stuck={stopped_stuck} stopped_step_cap={stopped_step_cap} stopped_leaf_cap={stopped_leaf_cap} caps=steps:{STEP_CAP},leaves:{LEAF_CAP}",
        different_appends.len()
    );
    for (bound, end, stored_id, results) in different_appends.iter().take(12) {
        println!("  candidate end_leaves={bound} stored=T{stored_id} end={end:?} branches={results:?}");
    }
    if both_append > 0 {
        for (bound, end, stored_id, results) in different_appends.iter().take(12) {
            if let [Outcome::Appended {
                tag: tag0,
                steps: steps0,
                leaves: leaves0,
            }, Outcome::Appended {
                tag: tag1,
                steps: steps1,
                leaves: leaves1,
            }] = results.as_slice()
            {
                println!(
                    "  end-detail leaves={bound} stored=T{stored_id} end={end:?} tag_outputs={tag0}/{tag1} steps={steps0}/{steps1} sizes={leaves0}/{leaves1}"
                );
            }
        }
    }
}

//! B03 bounded synthesis of a native pure-S discriminator for two queue tags.
//!
//! A hit must send tag S and tag SS to different variable-headed LO outcomes
//! while retaining the queue tail. This tests only the discriminator primitive;
//! it does not claim a cyclic-tag transition or a universal encoding.

use std::collections::HashSet;

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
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

fn leaves(term: &Expr) -> usize {
    match term {
        Expr::S | Expr::Var(_) => 1,
        Expr::App(left, right) => leaves(left) + leaves(right),
    }
}

fn trees(n: usize) -> Vec<Expr> {
    if n == 1 {
        return vec![Expr::S];
    }
    let mut out = Vec::new();
    for left_n in 1..n {
        for left in trees(left_n) {
            for right in trees(n - left_n) {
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
    head_step(left).map(|next_left| app(next_left, (**right).clone()))
}

fn head_var(term: &Expr) -> Option<u8> {
    let mut cur = term;
    while let Expr::App(left, _) = cur {
        cur = left;
    }
    match cur {
        Expr::Var(v) => Some(*v),
        Expr::S | Expr::App(_, _) => None,
    }
}

fn occurrences(term: &Expr, needle: u8) -> usize {
    match term {
        Expr::S => 0,
        Expr::Var(v) => usize::from(*v == needle),
        Expr::App(left, right) => occurrences(left, needle) + occurrences(right, needle),
    }
}

#[derive(Debug)]
enum End {
    Head(u8),
    Stuck,
    Budget,
}

fn reduce_head(mut term: Expr, step_cap: usize, leaf_cap: usize) -> (End, usize, Expr) {
    for steps in 0..=step_cap {
        if let Some(v) = head_var(&term) {
            return (End::Head(v), steps, term);
        }
        if steps == step_cap {
            return (End::Budget, steps, term);
        }
        let Some(next) = head_step(&term) else {
            return (End::Stuck, steps, term);
        };
        if leaves(&next) > leaf_cap {
            return (End::Budget, steps, term);
        }
        term = next;
    }
    unreachable!()
}

fn main() {
    const MAX_SELECTOR_LEAVES: usize = 10;
    const MAX_STEPS: usize = 64;
    const MAX_TERM_LEAVES: usize = 20_000;
    let tail = Expr::Var(2);
    let k0 = Expr::Var(0);
    let k1 = Expr::Var(1);
    let tag0 = Expr::S;
    let tag1 = app(Expr::S, Expr::S);
    let mut seen = HashSet::new();
    let mut candidates = 0usize;
    let mut budgets = 0usize;
    let mut hits = Vec::new();

    for n in 1..=MAX_SELECTOR_LEAVES {
        for selector in trees(n) {
            if !seen.insert(selector.clone()) {
                continue;
            }
            candidates += 1;
            let input0 = apply(
                selector.clone(),
                [tag0.clone(), tail.clone(), k0.clone(), k1.clone()],
            );
            let input1 = apply(
                selector.clone(),
                [tag1.clone(), tail.clone(), k0.clone(), k1.clone()],
            );
            let out0 = reduce_head(input0, MAX_STEPS, MAX_TERM_LEAVES);
            let out1 = reduce_head(input1, MAX_STEPS, MAX_TERM_LEAVES);
            if matches!(out0.0, End::Budget) || matches!(out1.0, End::Budget) {
                budgets += 1;
                continue;
            }
            let branch_ok = matches!(
                (&out0.0, &out1.0),
                (End::Head(0), End::Head(1)) | (End::Head(1), End::Head(0))
            );
            let tail_ok = occurrences(&out0.2, 2) > 0 && occurrences(&out1.2, 2) > 0;
            if branch_ok && tail_ok {
                hits.push((selector, out0, out1));
            }
        }
        println!(
            "selector_leaves={n} candidates={} cumulative_hits={}",
            seen.len(),
            hits.len()
        );
        if !hits.is_empty() {
            break;
        }
    }

    for (selector, out0, out1) in &hits {
        println!(
            "hit selector_leaves={} selector={selector:?} tag0={:?}/{}steps/tail={} tag1={:?}/{}steps/tail={}",
            leaves(selector),
            out0.0,
            out0.1,
            occurrences(&out0.2, 2),
            out1.0,
            out1.1,
            occurrences(&out1.2, 2),
        );
        println!("  residual0={:?}\n  residual1={:?}", out0.2, out1.2);
    }
    println!(
        "b03_tag_discriminator max_selector_leaves={MAX_SELECTOR_LEAVES} candidates={candidates} budgeted={budgets} hits={}",
        hits.len()
    );
}

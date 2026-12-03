//! Search small closed S terms for an ordinary LO implementation of
//! W f x = f x x. This target uses both inputs and introduces no erasure.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum Expr {
    S,
    Var(u8),
    App(Box<Expr>, Box<Expr>),
}

fn node(l: Expr, r: Expr) -> Expr {
    Expr::App(Box::new(l), Box::new(r))
}

fn leaves(t: &Expr) -> usize {
    match t {
        Expr::S | Expr::Var(_) => 1,
        Expr::App(l, r) => leaves(l) + leaves(r),
    }
}

enum StepOutcome {
    Contracted(Expr),
    Normal,
    LeafCap,
}

fn root_contract(t: &Expr, cap: usize) -> Option<StepOutcome> {
    let Expr::App(l1, z) = t else { return None };
    let Expr::App(l2, y) = l1.as_ref() else {
        return None;
    };
    let Expr::App(head, x) = l2.as_ref() else {
        return None;
    };
    if **head != Expr::S {
        return None;
    }
    if leaves(t) + leaves(z) - 1 > cap {
        return Some(StepOutcome::LeafCap);
    }
    Some(StepOutcome::Contracted(node(
        node((**x).clone(), (**z).clone()),
        node((**y).clone(), (**z).clone()),
    )))
}

fn lo_step(t: &Expr, cap: usize) -> StepOutcome {
    if let Some(outcome) = root_contract(t, cap) {
        return outcome;
    }
    let Expr::App(l, r) = t else {
        return StepOutcome::Normal;
    };
    match lo_step(l, cap) {
        StepOutcome::Contracted(next_l) => {
            return StepOutcome::Contracted(node(next_l, (**r).clone()));
        }
        StepOutcome::LeafCap => return StepOutcome::LeafCap,
        StepOutcome::Normal => {}
    }
    match lo_step(r, cap) {
        StepOutcome::Contracted(next_r) => StepOutcome::Contracted(node((**l).clone(), next_r)),
        outcome => outcome,
    }
}

fn trees(n: usize) -> Vec<Expr> {
    if n == 1 {
        return vec![Expr::S];
    }
    let mut out = Vec::new();
    for left_n in 1..n {
        for l in trees(left_n) {
            for r in trees(n - left_n) {
                out.push(node(l.clone(), r));
            }
        }
    }
    out
}

#[derive(Default)]
struct Counts {
    checked: usize,
    hit: usize,
    normal: usize,
    step_cap: usize,
    leaf_cap: usize,
}

fn main() {
    const MAX_G_LEAVES: usize = 10;
    const MAX_STEPS: usize = 96;
    const MAX_LEAVES: usize = 100_000;
    let f = Expr::Var(0);
    let x = Expr::Var(1);
    let target = node(node(f.clone(), x.clone()), x.clone());
    let mut counts = Counts::default();

    for g_leaves in 1..=MAX_G_LEAVES {
        for g in trees(g_leaves) {
            counts.checked += 1;
            let mut term = node(node(g.clone(), f.clone()), x.clone());
            let mut hit = false;
            for steps in 0..=MAX_STEPS {
                if term == target {
                    counts.hit += 1;
                    println!("W_witness\tg_leaves={g_leaves}\tsteps={steps}\tG={g:?}");
                    hit = true;
                    break;
                }
                if steps == MAX_STEPS {
                    counts.step_cap += 1;
                    break;
                }
                match lo_step(&term, MAX_LEAVES) {
                    StepOutcome::Contracted(next) => term = next,
                    StepOutcome::LeafCap => {
                        counts.leaf_cap += 1;
                        break;
                    }
                    StepOutcome::Normal => {
                        counts.normal += 1;
                        break;
                    }
                }
            }
            if hit {
                return;
            }
        }
    }
    println!(
        "bounded_summary\tchecked={}\thits={}\tnormal={}\tstep_cap={}\tleaf_cap={}\tmax_G_leaves={MAX_G_LEAVES}\tmax_steps={MAX_STEPS}\tmax_term_leaves={MAX_LEAVES}",
        counts.checked, counts.hit, counts.normal, counts.step_cap, counts.leaf_cap
    );
}

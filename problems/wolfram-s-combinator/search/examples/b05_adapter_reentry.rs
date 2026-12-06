//! Test whether one A02 zero/positive selector result, activated with one
//! further tower-coded bit, returns to the same selector-state family.
use lemora_pure_s::{app, Order, Term};

fn s() -> Term {
    Term::S
}

fn b() -> Term {
    app(s(), s())
}

fn tower(n: usize) -> Term {
    let b = b();
    let mut t = app(app(s(), b.clone()), b.clone());
    for _ in 0..n {
        t = app(b.clone(), t);
    }
    t
}

fn adapter_u() -> Term {
    app(s(), b())
}

fn adapter_z() -> Term {
    app(app(b(), app(b(), b())), adapter_u())
}

fn adapter_w() -> Term {
    app(app(b(), adapter_u()), adapter_z())
}

fn adapter_v(k: usize) -> Term {
    app(app(tower(k), b()), adapter_u())
}

fn zero_config() -> Term {
    let z = adapter_z();
    let w = adapter_w();
    app(
        app(s(), app(z.clone(), w.clone())),
        app(w, app(z, adapter_w())),
    )
}

fn positive_config(k: usize) -> Term {
    let v = adapter_v(k);
    app(app(s(), v.clone()), app(adapter_u(), v))
}

fn spine_arity(mut t: &Term) -> usize {
    let mut n = 0;
    while let Term::App(l, _) = t {
        n += 1;
        t = l;
    }
    n
}

fn head_spine(t: &Term) -> &Term {
    let mut p = t;
    while let Term::App(l, _) = p {
        p = l;
    }
    p
}

fn selector_level(t: &Term) -> Option<usize> {
    let mut args = Vec::new();
    let mut head = t;
    while let Term::App(l, r) = head {
        args.push(r.as_ref());
        head = l;
    }
    args.reverse();
    if *head != Term::S || args.len() < 3 {
        return None;
    }
    (0..=2).find(|&n| args[0] == &tower(n))
}

fn reduce(
    mut t: Term,
    step_cap: usize,
    leaf_cap: usize,
) -> (String, usize, Term, Vec<(usize, usize)>) {
    let mut selector_hits = Vec::new();
    if let Some(level) = selector_level(&t) {
        selector_hits.push((0, level));
    }
    for steps in 0..=step_cap {
        if steps == step_cap {
            return ("step-cap".into(), steps, t, selector_hits);
        }
        match t.step(Order::LeftOuter, leaf_cap) {
            Ok(Some(next)) => {
                t = next;
                if let Some(level) = selector_level(&t) {
                    selector_hits.push((steps + 1, level));
                }
            }
            Ok(None) => return ("normal-form".into(), steps, t, selector_hits),
            Err(err) => return (format!("{err:?}"), steps, t, selector_hits),
        }
    }
    unreachable!()
}

fn main() {
    const STEP_CAP: usize = 96;
    const LEAF_CAP: usize = 100_000;
    for (old_bit, state) in [
        (0, zero_config()),
        (1, positive_config(0)),
        (2, positive_config(1)),
    ] {
        for next_bit in 0..=1 {
            let start = app(state.clone(), tower(next_bit));
            let (end, steps, residual, selector_hits) = reduce(start, STEP_CAP, LEAF_CAP);
            println!(
                "old_bit={old_bit}\tnext_bit={next_bit}\tend={end}\tsteps={steps}\tspine={}\thead={:?}\tleaves={:?}\tselector_hits={selector_hits:?}",
                spine_arity(&residual),
                head_spine(&residual),
                residual.leaves().ok()
            );
        }
    }
}

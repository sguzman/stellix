//! Trace the strict-LO orbit at the zero endpoint of the SS wait recurrence.

use lemora_pure_s::{app, Order, Side, Term};

const LEAF_CAP: usize = 2_000_000;

fn tower(n: usize) -> Term {
    let b = app(Term::S, Term::S);
    let a = app(app(Term::S, b.clone()), b.clone());
    (0..n).fold(a, |t, _| app(b.clone(), t))
}

fn frame(label: usize, body: Term) -> Term {
    app(app(Term::S, tower(label)), body)
}

fn configuration(frames: &[usize], k: usize, l: usize) -> Term {
    frames
        .iter()
        .rev()
        .fold(app(tower(k), tower(l)), |body, r| frame(*r, body))
}

fn path(path: &[Side]) -> String {
    path.iter()
        .map(|side| match side {
            Side::L => 'L',
            Side::R => 'R',
        })
        .collect()
}

fn trace_zero_wait(frames: &[usize], horizon: usize) {
    let ss = app(Term::S, Term::S);
    let code = configuration(frames, 0, 0);
    let q = app(code, ss.clone());
    let h0 = app(app(tower(0), ss.clone()), q.clone());
    let wait0 = app(app(Term::S, h0.clone()), app(q.clone(), h0.clone()));
    let p = app(ss.clone(), ss.clone());
    let d = app(app(ss.clone(), p), q.clone());
    let activated = app(
        app(q.clone(), d.clone()),
        app(app(ss.clone(), q.clone()), d),
    );
    let expected = app(app(Term::S, activated), app(q.clone(), h0));
    let mut boundary = wait0.clone();
    let mut boundary_paths = Vec::new();
    for _ in 0..5 {
        let Some(address) = boundary.redexes(Order::LeftOuter).into_iter().next() else {
            break;
        };
        boundary_paths.push(path(&address));
        let Ok(Some(next)) = boundary.step(Order::LeftOuter, LEAF_CAP) else {
            break;
        };
        boundary = next;
    }
    println!(
        "b02_zero_wait_boundary frames={frames:?} steps={} exact_residual={} paths={boundary_paths:?}",
        boundary_paths.len(),
        boundary == expected
    );
    let mut wait0 = wait0;
    let mut paths = Vec::new();
    let mut checkpoints = Vec::new();
    let mut left_drift_violations = 0;
    let mut max_address_depth = 0;
    let mut stop = "horizon";

    for step in 0..horizon {
        let Some(address) = wait0.redexes(Order::LeftOuter).into_iter().next() else {
            stop = "normal";
            break;
        };
        if address.get(0) != Some(&Side::L)
            || address.get(1) != Some(&Side::R)
            || address[2..].contains(&Side::R)
        {
            left_drift_violations += 1;
        }
        max_address_depth = max_address_depth.max(address.len());
        if step % 32 == 0 || step + 1 == horizon {
            checkpoints.push((
                step,
                wait0.leaves().expect("bounded finite term"),
                wait0.redexes(Order::LeftOuter).len(),
                address.len(),
            ));
        }
        paths.push(path(&address));
        match wait0.step(Order::LeftOuter, LEAF_CAP) {
            Ok(Some(next)) => wait0 = next,
            Ok(None) => {
                stop = "normal";
                break;
            }
            Err(_) => {
                stop = "leaf_cap";
                break;
            }
        }
    }
    println!(
        "b02_zero_wait_base frames={frames:?} horizon={horizon} steps={} stop={stop} left_drift_violations={left_drift_violations} max_selected_depth={max_address_depth} checkpoints(step,leaves,redexes,next_depth)={checkpoints:?} first_paths={:?} last_path_depths={:?} leaves={} redexes={}",
        paths.len(),
        &paths[..paths.len().min(20)],
        paths[paths.len().saturating_sub(12)..]
            .iter()
            .map(String::len)
            .collect::<Vec<_>>(),
        wait0.leaves().expect("bounded finite term"),
        wait0.redexes(Order::LeftOuter).len()
    );
}

fn main() {
    let horizon = std::env::args()
        .nth(1)
        .map(|arg| arg.parse().expect("horizon must be an integer"))
        .unwrap_or(64);
    trace_zero_wait(&[], horizon);
    trace_zero_wait(&[0], horizon);
}

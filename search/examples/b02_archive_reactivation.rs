//! Probe whether applying one archive frame can reactivate its saved tower
//! without also exposing the active configuration.

use lemora_pure_s::{app, Order, Side, Term};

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

fn check_reactivation(frames: &[usize], k: usize, l: usize, horizon: usize) {
    let label = *frames.last().expect("at least one frame");
    let prefix = &frames[..frames.len() - 1];
    let input = app(configuration(frames, k, l), Term::S);
    let input_paths = input.redexes(Order::LeftOuter);
    assert_eq!(input_paths.first(), Some(&vec![]));

    let after = input
        .step(Order::LeftOuter, 2_000_000)
        .expect("bounded one-step frame application")
        .expect("the supplied argument activates the outer S frame");
    let expected = app(
        app(tower(label), Term::S),
        app(configuration(prefix, k, l), Term::S),
    );
    assert_eq!(after, expected);

    let redexes = after.redexes(Order::LeftOuter);
    let exposed_paths: Vec<String> = redexes.iter().map(|p| path(p)).collect();
    assert_eq!(redexes.first(), Some(&vec![Side::L]));
    assert!(redexes.iter().any(|p| p.first() == Some(&Side::L)));
    assert!(redexes.iter().any(|p| p.first() == Some(&Side::R)));
    let mut orbit = after;
    let mut selected_paths = Vec::new();
    let mut selected_right_branch = 0;
    let mut stop = "horizon";
    for _ in 0..horizon {
        let Some(address) = orbit.redexes(Order::LeftOuter).into_iter().next() else {
            stop = "normal";
            break;
        };
        if address.first() == Some(&Side::R) {
            selected_right_branch += 1;
        }
        selected_paths.push(path(&address));
        match orbit.step(Order::LeftOuter, 2_000_000) {
            Ok(Some(next)) => orbit = next,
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
        "b02_archive_reactivation frames={frames:?} active=({k},{l}) horizon={horizon} output_redex_paths={exposed_paths:?} lo_steps={} selected_right_branch={selected_right_branch} stop={stop} first_paths={:?} last_paths={:?} leaves={}",
        selected_paths.len(),
        &selected_paths[..selected_paths.len().min(8)],
        &selected_paths[selected_paths.len().saturating_sub(8)..],
        orbit.leaves().expect("finite term")
    );
}

fn main() {
    let mut cases = 0;
    for k in 0..=2 {
        for l in 0..=2 {
            check_reactivation(&[l], k, l, 32);
            check_reactivation(&[l, l], k, l, 32);
            cases += 2;
        }
    }
    check_reactivation(&[0], 0, 0, 512);
    println!("b02_archive_reactivation_cases={cases} frame_depths=1..2 k_l=0..2");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn applying_a_frozen_frame_activates_both_saved_components() {
        for k in 0..=2 {
            for l in 0..=2 {
                check_reactivation(&[l], k, l, 32);
                check_reactivation(&[l, l], k, l, 32);
            }
        }
    }
}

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

/// Compare frame arguments on the same canonical body. This searches for a
/// continuation whose strict-LO orbit actually enters the encoded-body side.
fn probe_frame_argument(label: usize, name: &str, argument: Term, horizon: usize) {
    let code = configuration(&[0], 0, 0);
    let input = app(frame(label, code), argument);
    let mut orbit = input
        .step(Order::LeftOuter, 2_000_000)
        .expect("bounded frame application")
        .expect("frame application has a root redex");
    let mut first_body_step = None;
    let mut stop = "horizon";
    let mut completed = 0;
    let mut selected_paths = Vec::new();
    for i in 0..horizon {
        let Some(address) = orbit.redexes(Order::LeftOuter).into_iter().next() else {
            stop = "normal";
            break;
        };
        if address.first() == Some(&Side::R) {
            first_body_step = Some((i, path(&address)));
            break;
        }
        if selected_paths.len() < 16 { selected_paths.push(path(&address)); }
        match orbit.step(Order::LeftOuter, 2_000_000) {
            Ok(Some(next)) => { orbit = next; completed += 1; }
            Ok(None) => { stop = "normal"; break; }
            Err(_) => { stop = "leaf_cap"; break; }
        }
    }
    println!(
        "b02_argument_probe label={label} argument={name} horizon={horizon} completed={completed} first_body_step={first_body_step:?} first_paths={selected_paths:?} stop={stop} leaves={}",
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
    let b = app(Term::S, Term::S);
    let sss = app(b.clone(), Term::S);
    for label in 0..=2 {
        probe_frame_argument(label, "S", Term::S, 512);
        probe_frame_argument(label, "SS", b.clone(), 512);
        probe_frame_argument(label, "SSS", sss.clone(), 512);
        probe_frame_argument(label, "T0", tower(0), 512);
        probe_frame_argument(label, "T1", tower(1), 512);
        probe_frame_argument(label, "T2", tower(2), 512);
    }
    println!("b02_archive_reactivation_cases={cases} frame_depths=1..2 k_l=0..2");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_tower_moves_applied_body_to_function_position_in_five_lo_steps() {
        let b = app(Term::S, Term::S);
        let arguments = [Term::S, b.clone(), tower(0), tower(1)];
        let codes = [configuration(&[], 0, 0), configuration(&[0], 1, 2)];
        let paths = [vec![Side::L], vec![Side::L], vec![], vec![Side::L], vec![]];
        for code in codes {
            for argument in &arguments {
                let p = app(b.clone(), argument.clone());
                let q = app(code.clone(), argument.clone());
                let d = app(app(argument.clone(), p), q.clone());
                let expected = app(app(q.clone(), d.clone()), app(app(argument.clone(), q), d));
                let mut actual = app(app(tower(0), argument.clone()), app(code.clone(), argument.clone()));
                for path in &paths {
                    assert_eq!(actual.redexes(Order::LeftOuter).first(), Some(path));
                    actual = actual.contract(path, 2_000_000).expect("exact LO macro step");
                }
                assert_eq!(actual, expected);
            }
        }
    }

    #[test]
    fn positive_tower_moves_applied_body_into_the_continuation() {
        let b = app(Term::S, Term::S);
        let arguments = [Term::S, b.clone(), tower(0), tower(1)];
        let codes = [configuration(&[], 0, 0), configuration(&[0], 1, 2)];
        for code in codes {
            for argument in &arguments {
                let q = app(code.clone(), argument.clone());
                for n in 0..=2 {
                    let expected = app(
                        app(argument.clone(), q.clone()),
                        app(app(tower(n), argument.clone()), q.clone()),
                    );
                    let mut actual = app(frame(n + 1, code.clone()), argument.clone());
                    assert_eq!(actual.redexes(Order::LeftOuter).first(), Some(&vec![]));
                    actual = actual.contract(&[], 2_000_000).expect("apply frame");
                    assert_eq!(actual, app(app(tower(n + 1), argument.clone()), q.clone()));
                    assert_eq!(actual.redexes(Order::LeftOuter).first(), Some(&vec![Side::L]));
                    actual = actual.contract(&[Side::L], 2_000_000).expect("positive layer");
                    assert_eq!(actual.redexes(Order::LeftOuter).first(), Some(&vec![]));
                    actual = actual.contract(&[], 2_000_000).expect("continuation application");
                    assert_eq!(actual, expected);
                }
            }
        }
    }

    #[test]
    fn positive_one_frame_with_ss_argument_selects_the_iterator_before_body() {
        let b = app(Term::S, Term::S);
        for n in 0..=2 {
            let code = configuration(&[0], 0, 0);
            let q = app(code.clone(), b.clone());
            let h = app(app(tower(n), b.clone()), q.clone());
            let iter_layer = if n == 0 {
                app(app(b.clone(), b.clone()), app(b.clone(), b.clone()))
            } else {
                app(
                    app(Term::S, b.clone()),
                    app(tower(n - 1), b.clone()),
                )
            };
            let h_next = app(iter_layer, q.clone());
            let expected = app(app(Term::S, h_next), app(q.clone(), h));
            let mut actual = app(frame(n + 1, code), b.clone());
            let paths = [
                vec![],
                vec![Side::L],
                vec![],
                vec![],
                vec![Side::L, Side::R, Side::L],
            ];
            for path in paths {
                assert_eq!(actual.redexes(Order::LeftOuter).first(), Some(&path));
                actual = actual.contract(&path, 2_000_000).expect("expected LO step");
            }
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn ss_wait_state_peels_one_positive_iterator_layer() {
        let b = app(Term::S, Term::S);
        let code = configuration(&[0], 0, 0);
        let q = app(code, b.clone());
        for n in 0..=3 {
            let h = app(app(tower(n + 1), b.clone()), q.clone());
            let h_prev = app(app(tower(n), b.clone()), q.clone());
            let wait = app(app(Term::S, h.clone()), app(q.clone(), h.clone()));
            let wait_prev = app(
                app(
                    Term::S,
                    app(
                        app(Term::S, h_prev.clone()),
                        app(q.clone(), h_prev),
                    ),
                ),
                app(q.clone(), h),
            );
            let paths = [
                vec![Side::L, Side::R, Side::L],
                vec![Side::L, Side::R],
                vec![Side::L, Side::R],
            ];
            let mut actual = wait;
            for path in paths {
                assert_eq!(actual.redexes(Order::LeftOuter).first(), Some(&path));
                actual = actual.contract(&path, 2_000_000).expect("wait recurrence step");
            }
            assert_eq!(actual, wait_prev);
        }
    }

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

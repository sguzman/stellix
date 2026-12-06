//! Test whether the active prefix continues reducing before the actual
//! trailing branch becomes the leftmost-outermost redex.

use lemora_pure_s::{app, Order, Side, Term};

const STEP_CAP: usize = 128;
const LEAF_CAP: usize = 2_000_000;

fn tower(n: usize) -> Term {
    let b = app(Term::S, Term::S);
    let a = app(app(Term::S, b.clone()), b.clone());
    (0..n).fold(a, |t, _| app(b.clone(), t))
}

fn controls() -> Vec<Term> {
    fn trees(leaves: usize) -> Vec<Term> {
        if leaves == 1 {
            return vec![Term::S];
        }
        let mut out = Vec::new();
        for left_size in 1..leaves {
            for left in trees(left_size) {
                for right in trees(leaves - left_size) {
                    out.push(app(left.clone(), right));
                }
            }
        }
        out
    }
    (1..=3).flat_map(trees).collect()
}

fn sss() -> Term {
    app(app(Term::S, Term::S), Term::S)
}

fn apply_args(mut term: Term, args: &[Term]) -> Term {
    for arg in args {
        term = app(term, arg.clone());
    }
    term
}

fn spine_args(term: &Term) -> usize {
    match term {
        Term::S => 0,
        Term::App(left, _) => 1 + spine_args(left),
    }
}

fn s_redex_args(term: &Term) -> Option<(&Term, &Term, &Term)> {
    let Term::App(left, z) = term else {
        return None;
    };
    let Term::App(left, y) = left.as_ref() else {
        return None;
    };
    let Term::App(head, x) = left.as_ref() else {
        return None;
    };
    (head.as_ref() == &Term::S).then_some((x, y, z))
}

fn active_state(k: usize, b: &Term, c: &Term, d: &Term) -> Term {
    let a = sss();
    let step = app(Term::S, app(app(Term::S, a.clone()), b.clone()));
    let zero = app(app(Term::S, c.clone()), d.clone());
    let p = app(app(tower(k), step), zero.clone());
    app(
        app(app(a, p.clone()), app(b.clone(), p.clone())),
        app(zero, p),
    )
}

fn active_suffix(k: usize, b: &Term, c: &Term, d: &Term) -> Vec<Term> {
    let a = sss();
    let step = app(Term::S, app(app(Term::S, a), b.clone()));
    let zero = app(app(Term::S, c.clone()), d.clone());
    let p = app(app(tower(k + 1), step), zero.clone());
    vec![
        app(b.clone(), p.clone()),
        app(app(Term::S, p.clone()), app(b.clone(), p.clone())),
        app(zero, p),
    ]
}

fn verify_active_decrements() -> usize {
    let cs = controls();
    let mut cases = 0;
    for b in &cs {
        for c in &cs {
            for d in &cs {
                for k in 0..=4 {
                    for suffix_len in 0..=3 {
                        let old_suffix = (0..suffix_len)
                            .map(|i| cs[(i + k) % cs.len()].clone())
                            .collect::<Vec<_>>();
                        let source = apply_args(active_state(k + 1, b, c, d), &old_suffix);
                        let mut expected_suffix = active_suffix(k, b, c, d);
                        expected_suffix.extend(old_suffix);
                        let expected = apply_args(active_state(k, b, c, d), &expected_suffix);
                        let mut actual = source;
                        for _ in 0..6 {
                            actual = actual
                                .step(Order::LeftOuter, LEAF_CAP)
                                .expect("bounded exact recurrence trace")
                                .expect("Lean-proved six-step recurrence has a redex");
                        }
                        assert_eq!(actual, expected);
                        cases += 1;
                    }
                }
            }
        }
    }
    cases
}

fn verify_full_descents() -> usize {
    let cs = controls();
    let mut cases = 0;
    for b in &cs {
        for c in &cs {
            for d in &cs {
                for n in 0..=4 {
                    for suffix_len in 0..=3 {
                        let old_suffix = (0..suffix_len)
                            .map(|i| cs[(i + n) % cs.len()].clone())
                            .collect::<Vec<_>>();
                        let source = apply_args(active_state(n, b, c, d), &old_suffix);
                        let mut expected_suffix = (0..n)
                            .flat_map(|k| active_suffix(k, b, c, d))
                            .collect::<Vec<_>>();
                        expected_suffix.extend(old_suffix);
                        let expected = apply_args(active_state(0, b, c, d), &expected_suffix);
                        let mut actual = source;
                        for _ in 0..(6 * n) {
                            actual = actual
                                .step(Order::LeftOuter, LEAF_CAP)
                                .expect("bounded exact full-descent trace")
                                .expect("positive active tower has the next descent redex");
                        }
                        assert_eq!(actual, expected);
                        cases += 1;
                    }
                }
            }
        }
    }
    cases
}

fn verify_zero_boundary_transitions() -> usize {
    let cs = controls();
    let a = sss();
    let mut cases = 0;
    for b in &cs {
        for c in &cs {
            for d in &cs {
                let step = app(Term::S, app(app(Term::S, a.clone()), b.clone()));
                let zero = app(app(Term::S, c.clone()), d.clone());
                let p = app(app(tower(0), step), zero.clone());
                let generated = vec![
                    app(b.clone(), p.clone()),
                    app(app(Term::S, p.clone()), app(b.clone(), p.clone())),
                    app(zero, p),
                ];
                for suffix_len in 0..=3 {
                    let old_suffix = (0..suffix_len)
                        .map(|i| cs[(i + cases) % cs.len()].clone())
                        .collect::<Vec<_>>();
                    let source = apply_args(active_state(0, b, c, d), &old_suffix);
                    let mut expected_suffix = generated.clone();
                    expected_suffix.extend(old_suffix);
                    let expected = apply_args(zero_residual(&a, b, c, d), &expected_suffix);
                    let mut actual = source;
                    for _ in 0..8 {
                        actual = actual
                            .step(Order::LeftOuter, LEAF_CAP)
                            .expect("bounded exact zero-boundary trace")
                            .expect("zero-boundary path has the next redex");
                    }
                    assert_eq!(actual, expected);
                    cases += 1;
                }
            }
        }
    }
    cases
}

fn verify_zero_rearm_transitions() -> usize {
    let cs = controls();
    let a = sss();
    let mut cases = 0;
    for b in &cs {
        for d in &cs {
            let step = app(Term::S, app(app(Term::S, a.clone()), b.clone()));
            let zero = app(app(Term::S, a.clone()), d.clone());
            let p = app(app(tower(0), step.clone()), zero.clone());
            let q = app(
                app(step.clone(), app(app(Term::S, Term::S), step.clone())),
                zero.clone(),
            );
            let old_archive = vec![
                app(b.clone(), p.clone()),
                app(app(Term::S, p.clone()), app(b.clone(), p.clone())),
                app(zero.clone(), p),
            ];
            let new_archive = vec![
                app(d.clone(), q.clone()),
                app(app(Term::S, q.clone()), app(d.clone(), q.clone())),
                app(app(step.clone(), zero.clone()), q.clone()),
            ];
            for suffix_len in 0..=3 {
                let old_suffix = (0..suffix_len)
                    .map(|i| cs[(i + cases) % cs.len()].clone())
                    .collect::<Vec<_>>();
                let source = apply_args(active_state(0, b, &a, d), &old_suffix);
                let mut expected_suffix = new_archive.clone();
                expected_suffix.extend(old_archive.iter().cloned());
                expected_suffix.extend(old_suffix);
                let rearmed = app(
                    app(app(a.clone(), zero.clone()), app(b.clone(), zero.clone())),
                    app(app(app(Term::S, Term::S), step.clone()), zero.clone()),
                );
                let expected = apply_args(rearmed, &expected_suffix);
                let mut actual = source;
                for _ in 0..12 {
                    actual = actual
                        .step(Order::LeftOuter, LEAF_CAP)
                        .expect("bounded exact zero-rearm trace")
                        .expect("zero-rearm path has the next redex");
                }
                assert_eq!(actual, expected);
                cases += 1;
            }
        }
    }
    cases
}

fn verify_zero_cycle_transitions() -> usize {
    let cs = controls();
    let a = sss();
    let mut cases = 0;
    for b in &cs {
        for d in &cs {
            let step = app(Term::S, app(app(Term::S, a.clone()), b.clone()));
            let zero = app(app(Term::S, a.clone()), d.clone());
            let q = app(
                app(step.clone(), app(app(Term::S, Term::S), step.clone())),
                zero.clone(),
            );
            let p0 = app(app(tower(0), step.clone()), zero.clone());
            let old_archive = vec![
                app(b.clone(), p0.clone()),
                app(app(Term::S, p0.clone()), app(b.clone(), p0.clone())),
                app(zero.clone(), p0),
            ];
            let rearm_archive = vec![
                app(d.clone(), q.clone()),
                app(app(Term::S, q.clone()), app(d.clone(), q.clone())),
                app(app(step.clone(), zero.clone()), q.clone()),
            ];
            for suffix_len in 0..=3 {
                let old_suffix = (0..suffix_len)
                    .map(|i| cs[(i + cases) % cs.len()].clone())
                    .collect::<Vec<_>>();
                let mut source_suffix = rearm_archive.clone();
                source_suffix.extend(old_archive.iter().cloned());
                source_suffix.extend(old_suffix.clone());
                let rearmed = app(
                    app(app(a.clone(), zero.clone()), app(b.clone(), zero.clone())),
                    app(app(app(Term::S, Term::S), step.clone()), zero.clone()),
                );
                let source = apply_args(rearmed, &source_suffix);
                let payload = app(b.clone(), zero.clone());
                let next_state = app(
                    app(
                        app(a.clone(), payload.clone()),
                        app(d.clone(), payload.clone()),
                    ),
                    app(app(Term::S, zero.clone()), payload),
                );
                let mut expected_suffix =
                    vec![app(app(app(Term::S, Term::S), step.clone()), zero.clone())];
                expected_suffix.extend(source_suffix);
                let expected = apply_args(next_state, &expected_suffix);
                let mut actual = source;
                for _ in 0..3 {
                    actual = actual
                        .step(Order::LeftOuter, LEAF_CAP)
                        .expect("bounded exact zero-cycle trace")
                        .expect("zero-cycle path has the next redex");
                }
                assert_eq!(actual, expected);
                cases += 1;
            }
        }
    }
    cases
}

fn verify_zero_double_cycle() -> usize {
    let a = sss();
    let lift = app(Term::S, a.clone());
    let step = app(Term::S, app(app(Term::S, a.clone()), lift.clone()));
    let zero = app(lift.clone(), lift.clone());
    let b_step = app(Term::S, Term::S);
    let q = app(app(step.clone(), app(b_step, step.clone())), zero.clone());
    let p0 = app(app(tower(0), step.clone()), zero.clone());
    let old_archive = vec![
        app(lift.clone(), p0.clone()),
        app(app(Term::S, p0.clone()), app(lift.clone(), p0.clone())),
        app(zero.clone(), p0),
    ];
    let rearm_archive = vec![
        app(lift.clone(), q.clone()),
        app(app(Term::S, q.clone()), app(lift.clone(), q.clone())),
        app(app(step.clone(), zero.clone()), q.clone()),
    ];
    let p1 = app(lift.clone(), zero.clone());
    let p2 = app(lift.clone(), p1.clone());
    let mut cases = 0;
    for suffix_len in 0..=3 {
        let old_suffix = controls().into_iter().take(suffix_len).collect::<Vec<_>>();
        let source_state = app(
            app(
                app(a.clone(), zero.clone()),
                app(lift.clone(), zero.clone()),
            ),
            app(app(app(Term::S, Term::S), step.clone()), zero.clone()),
        );
        let mut source_suffix = rearm_archive.clone();
        source_suffix.extend(old_archive.iter().cloned());
        source_suffix.extend(old_suffix.clone());
        let source = apply_args(source_state, &source_suffix);
        let next_state = app(
            app(app(a.clone(), p2.clone()), app(zero.clone(), p2.clone())),
            app(app(Term::S, p1.clone()), p2.clone()),
        );
        let mut expected_suffix = vec![app(app(Term::S, zero.clone()), p1.clone())];
        expected_suffix.push(app(app(app(Term::S, Term::S), step.clone()), zero.clone()));
        expected_suffix.extend(rearm_archive.iter().cloned());
        expected_suffix.extend(old_archive.iter().cloned());
        expected_suffix.extend(old_suffix.clone());
        let expected = apply_args(next_state, &expected_suffix);
        let mut actual = source;
        for _ in 0..6 {
            actual = actual
                .step(Order::LeftOuter, LEAF_CAP)
                .expect("bounded exact two-cycle trace")
                .expect("second zero-cycle peel has the next redex");
        }
        assert_eq!(actual, expected);

        let p3 = app(zero.clone(), p2.clone());
        assert_eq!(spine_args(&p3), 3);
        let triple_state = app(
            app(app(a.clone(), p3.clone()), app(p1.clone(), p3.clone())),
            app(app(Term::S, p2.clone()), p3),
        );
        let mut triple_suffix = vec![
            app(app(Term::S, p1.clone()), p2.clone()),
            app(app(Term::S, zero.clone()), p1.clone()),
            app(app(app(Term::S, Term::S), step.clone()), zero.clone()),
        ];
        triple_suffix.extend(rearm_archive.iter().cloned());
        triple_suffix.extend(old_archive.iter().cloned());
        triple_suffix.extend(old_suffix);
        let expected_triple = apply_args(triple_state, &triple_suffix);
        for _ in 0..3 {
            actual = actual
                .step(Order::LeftOuter, LEAF_CAP)
                .expect("bounded exact third-cycle trace")
                .expect("third peel has the next redex");
        }
        assert_eq!(actual, expected_triple);
        if suffix_len == 0 {
            let mut orbit = actual;
            let mut path_depths = Vec::new();
            let mut redex_fingerprints = Vec::new();
            let mut stop = "horizon";
            for _ in 0..256 {
                let Some(path) = orbit.redexes(Order::LeftOuter).into_iter().next() else {
                    stop = "normal";
                    break;
                };
                assert!(path.iter().all(|side| *side == Side::L));
                path_depths.push(path.len());
                let (x, y, z) = s_redex_args(orbit.at(&path).expect("selected address exists"))
                    .expect("selected leftmost redex has S arguments");
                redex_fingerprints.push((
                    path.len(),
                    x.leaves().expect("bounded x leaves"),
                    y.leaves().expect("bounded y leaves"),
                    z.leaves().expect("bounded z leaves"),
                    spine_args(x),
                    spine_args(y),
                    spine_args(z),
                ));
                match orbit.step(Order::LeftOuter, LEAF_CAP) {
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
            let mut phase_periods = Vec::new();
            for period in 1..=64.min(redex_fingerprints.len()) {
                let same_spine_phases = (0..redex_fingerprints.len() - period).all(|i| {
                    (
                        redex_fingerprints[i].4,
                        redex_fingerprints[i].5,
                        redex_fingerprints[i].6,
                    ) == (
                        redex_fingerprints[i + period].4,
                        redex_fingerprints[i + period].5,
                        redex_fingerprints[i + period].6,
                    )
                });
                if same_spine_phases {
                    let depth_deltas: Vec<isize> = (0..path_depths.len() - period)
                        .map(|i| path_depths[i + period] as isize - path_depths[i] as isize)
                        .collect();
                    let depth_delta_bounds = (
                        *depth_deltas
                            .iter()
                            .min()
                            .expect("nonempty period differences"),
                        *depth_deltas
                            .iter()
                            .max()
                            .expect("nonempty period differences"),
                    );
                    phase_periods.push((period, depth_delta_bounds));
                }
            }
            println!(
                "post_third_peel_lo_probe horizon=256 steps={} stop={stop} first_path_depths={:?} last_path_depths={:?} first_redex_fingerprints={:?} last_redex_fingerprints={:?} spine_phase_periods={phase_periods:?} leaves={} redexes={}",
                path_depths.len(),
                &path_depths[..path_depths.len().min(12)],
                &path_depths[path_depths.len().saturating_sub(12)..],
                &redex_fingerprints[..redex_fingerprints.len().min(8)],
                &redex_fingerprints[redex_fingerprints.len().saturating_sub(8)..],
                orbit.leaves().expect("bounded probe leaves"),
                orbit.redexes(Order::LeftOuter).len()
            );
        }
        cases += 1;
    }
    cases
}

fn verify_sss_payload_peel() -> usize {
    let cs = controls();
    let a = sss();
    let mut cases = 0;
    for c in &cs {
        for d in &cs {
            for y in &cs {
                for z in &cs {
                    let payload = app(app(Term::S, c.clone()), d.clone());
                    for suffix_len in 0..=3 {
                        let suffix = (0..suffix_len)
                            .map(|i| cs[(i + cases) % cs.len()].clone())
                            .collect::<Vec<_>>();
                        let source = apply_args(
                            app(app(app(a.clone(), payload.clone()), y.clone()), z.clone()),
                            &suffix,
                        );
                        let peeled = app(app(Term::S, payload.clone()), y.clone());
                        let output = app(
                            app(
                                app(app(c.clone(), y.clone()), app(d.clone(), y.clone())),
                                peeled,
                            ),
                            z.clone(),
                        );
                        let expected = apply_args(output, &suffix);
                        let mut actual = source;
                        for _ in 0..3 {
                            actual = actual
                                .step(Order::LeftOuter, LEAF_CAP)
                                .expect("bounded exact SSS payload-peel trace")
                                .expect("SSS payload-peel path has the next redex");
                        }
                        assert_eq!(actual, expected);
                        cases += 1;
                    }
                }
            }
        }
    }
    cases
}

fn verify_zero_reentry_horizon() -> (usize, usize, usize, usize, usize) {
    let cs = controls();
    let a = sss();
    let mut patterns = 0;
    let mut transitions = 0;
    let mut hits = 0;
    let mut normal = 0;
    let mut leaf_caps = 0;
    for b in &cs {
        for d in &cs {
            let step = app(Term::S, app(app(Term::S, a.clone()), b.clone()));
            let zero = app(app(Term::S, a.clone()), d.clone());
            let p0 = app(app(tower(0), step), zero.clone());
            let archive = vec![
                app(b.clone(), p0.clone()),
                app(app(Term::S, p0.clone()), app(b.clone(), p0.clone())),
                app(zero, p0),
            ];
            let mut actual = apply_args(zero_residual(&a, b, &a, d), &archive);
            let mut targets = Vec::new();
            for next_b in &cs {
                for next_c in &cs {
                    for next_d in &cs {
                        for k in 0..=8 {
                            targets.push(apply_args(
                                active_state(k, next_b, next_c, next_d),
                                &archive,
                            ));
                        }
                    }
                }
            }
            for horizon in 0..=32 {
                if targets.iter().any(|target| target == &actual) {
                    hits += 1;
                    break;
                }
                if horizon == 32 {
                    break;
                }
                match actual.step(Order::LeftOuter, LEAF_CAP) {
                    Ok(Some(next)) => {
                        actual = next;
                        transitions += 1;
                    }
                    Ok(None) => {
                        normal += 1;
                        break;
                    }
                    Err(_) => {
                        leaf_caps += 1;
                        break;
                    }
                }
            }
            patterns += 1;
        }
    }
    (patterns, transitions, hits, normal, leaf_caps)
}

fn render(term: &Term) -> String {
    match term {
        Term::S => "S".to_owned(),
        Term::App(left, right) => format!("({} {})", render(left), render(right)),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Stop {
    Horizon,
    Normal,
    GarbageSelected,
    LeafCap,
}

fn active_prefix_horizon(mut term: Term) -> (usize, Stop) {
    for steps in 0..STEP_CAP {
        let redexes = term.redexes(Order::LeftOuter);
        let Some(path) = redexes.first() else {
            return (steps, Stop::Normal);
        };
        // The entire active prefix is the left child of the trailing argument.
        // A root redex consumes the trailing argument as its third S argument;
        // a right redex evaluates within the trailing branch.
        if path.is_empty() || path[0] == Side::R {
            return (steps, Stop::GarbageSelected);
        }
        term = match term.contract(path, LEAF_CAP) {
            Ok(next) => next,
            Err(_) => return (steps, Stop::LeafCap),
        };
    }
    (STEP_CAP, Stop::Horizon)
}

fn positive_residual(k: usize, a: &Term, b: &Term, c: &Term, d: &Term) -> Term {
    let step = app(Term::S, app(app(Term::S, a.clone()), b.clone()));
    let zero = app(app(Term::S, c.clone()), d.clone());
    let predecessor = app(app(tower(k), step), zero.clone());
    let active = app(
        app(a.clone(), predecessor.clone()),
        app(b.clone(), predecessor.clone()),
    );
    app(active, app(zero, predecessor))
}

fn zero_residual(a: &Term, b: &Term, c: &Term, d: &Term) -> Term {
    let step = app(Term::S, app(app(Term::S, a.clone()), b.clone()));
    let zero = app(app(Term::S, c.clone()), d.clone());
    let payload = app(
        app(step.clone(), app(app(Term::S, Term::S), step.clone())),
        zero.clone(),
    );
    let active = app(
        app(c.clone(), payload.clone()),
        app(d.clone(), payload.clone()),
    );
    app(active, app(app(step, zero), payload))
}

fn main() {
    let cs = controls();
    let mut histogram = [0usize; STEP_CAP + 1];
    let mut stop_counts = [0usize; 4];
    let mut robust = Vec::new();
    let mut tested = 0usize;
    for a in &cs {
        for b in &cs {
            for c in &cs {
                for d in &cs {
                    let mut minimum = STEP_CAP;
                    for k in 1..=3 {
                        let (steps, stop) = active_prefix_horizon(positive_residual(k, a, b, c, d));
                        minimum = minimum.min(steps);
                        stop_counts[match stop {
                            Stop::Horizon => 0,
                            Stop::Normal => 1,
                            Stop::GarbageSelected => 2,
                            Stop::LeafCap => 3,
                        }] += 1;
                        tested += 1;
                    }
                    let (steps, stop) = active_prefix_horizon(zero_residual(a, b, c, d));
                    minimum = minimum.min(steps);
                    stop_counts[match stop {
                        Stop::Horizon => 0,
                        Stop::Normal => 1,
                        Stop::GarbageSelected => 2,
                        Stop::LeafCap => 3,
                    }] += 1;
                    tested += 1;
                    histogram[minimum] += 1;
                    if minimum >= 8 {
                        robust.push((minimum, render(a), render(b), render(c), render(d)));
                    }
                }
            }
        }
    }
    robust.sort_by(|x, y| y.0.cmp(&x.0).then_with(|| x.1.cmp(&y.1)));
    println!("a03_garbage_activation controls_per_slot={} tuples={} branch_cases={} step_cap={} leaf_cap={}", cs.len(), cs.len().pow(4), tested, STEP_CAP, LEAF_CAP);
    println!(
        "stop_counts horizon={} normal={} garbage_or_crossing={} leaf_cap={}",
        stop_counts[0], stop_counts[1], stop_counts[2], stop_counts[3]
    );
    println!(
        "minimum_safe_horizon_histogram={:?}",
        histogram
            .iter()
            .enumerate()
            .filter(|(_, n)| **n > 0)
            .collect::<Vec<_>>()
    );
    println!("tuples_safe_for_at_least_8_steps={}", robust.len());
    for (steps, a, b, c, d) in robust.iter().take(32) {
        println!("candidate safe_steps={steps} a={a} b={b} c={c} d={d}");
    }
    let recurrence_cases = verify_active_decrements();
    println!("sss_positive_active_decrement_cases={recurrence_cases} exact_steps=6 levels=0..4 control_triples=64 suffix_lengths=0..3");
    let descent_cases = verify_full_descents();
    println!("sss_positive_active_full_descent_cases={descent_cases} max_counter=4 suffix_lengths=0..3 exact_steps=6n");
    let zero_cases = verify_zero_boundary_transitions();
    println!("sss_zero_boundary_transition_cases={zero_cases} control_triples=64 suffix_lengths=0..3 exact_steps=8");
    let rearm_cases = verify_zero_rearm_transitions();
    println!("sss_zero_rearm_transition_cases={rearm_cases} control_pairs=16 suffix_lengths=0..3 exact_steps=12");
    let cycle_cases = verify_zero_cycle_transitions();
    println!("sss_zero_cycle_transition_cases={cycle_cases} control_pairs=16 suffix_lengths=0..3 exact_steps=3");
    let double_cycle_cases = verify_zero_double_cycle();
    println!("sss_zero_double_cycle_cases={double_cycle_cases} lift=S_SSS suffix_lengths=0..3 exact_steps=6");
    println!("sss_zero_third_peel_cases={double_cycle_cases} suffix_lengths=0..3 exact_steps=9 post_payload_spine_args=3");
    let peel_cases = verify_sss_payload_peel();
    println!("sss_control_peel_cases={peel_cases} control_quadruples=256 suffix_lengths=0..3 exact_steps=3");
    let (decoder_patterns, decoder_steps, decoder_hits, decoder_normal, decoder_caps) =
        verify_zero_reentry_horizon();
    println!("sss_zero_reentry_horizon patterns={decoder_patterns} lo_steps={decoder_steps} exact_state_hits={decoder_hits} normal={decoder_normal} leaf_caps={decoder_caps} horizon=32 target_controls=64 counter_levels=0..8 archive=exact_three_term_suffix");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn three_s_positive_active_state_decrements_with_appended_garbage() {
        assert_eq!(verify_active_decrements(), 1_280);
        assert_eq!(verify_full_descents(), 1_280);
        assert_eq!(verify_zero_boundary_transitions(), 256);
        assert_eq!(verify_zero_rearm_transitions(), 64);
        assert_eq!(verify_zero_cycle_transitions(), 64);
        assert_eq!(verify_zero_double_cycle(), 4);
        assert_eq!(verify_sss_payload_peel(), 1_024);
        let (patterns, _, hits, _, _) = verify_zero_reentry_horizon();
        assert_eq!(patterns, 16);
        assert_eq!(hits, 0);
    }
}

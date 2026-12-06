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

fn spine_arity(term: &Term) -> usize {
    match term {
        Term::S => 0,
        Term::App(left, _) => 1 + spine_arity(left),
    }
}

fn automaton_state(term: &Term, automaton: &lemora_pure_s::Automaton) -> usize {
    match term {
        Term::S => automaton.leaf,
        Term::App(left, right) => {
            automaton.delta[automaton_state(left, automaton)][automaton_state(right, automaton)]
        }
    }
}

fn strip_right_args(mut term: &Term, count: usize) -> &Term {
    for _ in 0..count {
        let Term::App(left, _) = term else {
            panic!("active-core projection exceeds the term spine")
        };
        term = left;
    }
    term
}

fn root_args(term: &Term) -> Option<(&Term, &Term, &Term)> {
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

fn check_positive_frame_with_suffix(frames: &[usize], n: usize) {
    let ss = app(Term::S, Term::S);
    let body = configuration(frames, 0, 0);
    let q = app(body.clone(), ss.clone());
    let p = app(ss.clone(), ss.clone());
    let d = app(app(ss.clone(), p), q.clone());
    let continuation = app(app(ss.clone(), q.clone()), d.clone());
    let mut current = app(
        app(app(frame(n + 1, body), ss.clone()), d.clone()),
        continuation.clone(),
    );
    let iterator_tail = app(app(tower(n), ss.clone()), q.clone());
    let expected = app(app(app(app(ss, q), iterator_tail), d), continuation);
    let mut paths = Vec::new();
    for _ in 0..3 {
        let Some(address) = current.redexes(Order::LeftOuter).into_iter().next() else {
            break;
        };
        paths.push(path(&address));
        let Ok(Some(next)) = current.step(Order::LeftOuter, LEAF_CAP) else {
            break;
        };
        current = next;
    }
    println!(
        "b02_positive_frame_suffix frames={frames:?} n={n} steps={} exact_residual={} paths={paths:?}",
        paths.len(),
        current == expected
    );
}

fn check_zero_wait_positive_archive(frames: &[usize], n: usize) {
    let ss = app(Term::S, Term::S);
    let body = configuration(frames, 0, 0);
    let code = frame(n + 1, body.clone());
    let q = app(code, ss.clone());
    let h = app(app(tower(0), ss.clone()), q.clone());
    let p = app(ss.clone(), ss.clone());
    let d = app(app(ss.clone(), p), q.clone());
    let r = app(app(ss.clone(), q.clone()), d.clone());
    let mut current = app(app(Term::S, h.clone()), app(q.clone(), h.clone()));
    let body_applied = app(body, ss.clone());
    let lower_iterator = app(app(tower(n), ss.clone()), body_applied.clone());
    let copied_body = app(app(ss.clone(), body_applied), lower_iterator);
    let left = app(app(copied_body, d), r);
    let expected = app(app(Term::S, left), app(q, h));
    let mut paths = Vec::new();
    for _ in 0..8 {
        let Some(address) = current.redexes(Order::LeftOuter).into_iter().next() else {
            break;
        };
        paths.push(path(&address));
        let Ok(Some(next)) = current.step(Order::LeftOuter, LEAF_CAP) else {
            break;
        };
        current = next;
    }
    println!(
        "b02_zero_wait_positive_archive frames={frames:?} n={n} steps={} exact_residual={} paths={paths:?}",
        paths.len(),
        current == expected
    );
}

fn check_zero_wait_positive_archive_push(frames: &[usize], n: usize) {
    let ss = app(Term::S, Term::S);
    let body = configuration(frames, 0, 0);
    let code = frame(n + 1, body.clone());
    let q = app(code, ss.clone());
    let q_body = app(body, ss.clone());
    let h = app(app(tower(0), ss.clone()), q.clone());
    let p = app(ss.clone(), ss.clone());
    let d = app(app(ss.clone(), p.clone()), q.clone());
    let r = app(app(ss.clone(), q.clone()), d.clone());
    let iterator = app(app(tower(n), ss.clone()), q_body.clone());
    let pushed = app(
        app(iterator.clone(), d.clone()),
        app(app(q_body.clone(), iterator.clone()), d.clone()),
    );
    let expected = app(
        app(Term::S, app(pushed, r.clone())),
        app(q.clone(), h.clone()),
    );
    let mut current = app(app(Term::S, h.clone()), app(q.clone(), h.clone()));
    let mut paths = Vec::new();
    for _ in 0..10 {
        let Some(address) = current.redexes(Order::LeftOuter).into_iter().next() else {
            break;
        };
        paths.push(path(&address));
        let Ok(Some(next)) = current.step(Order::LeftOuter, LEAF_CAP) else {
            break;
        };
        current = next;
    }
    println!(
        "b02_zero_wait_positive_archive_push frames={frames:?} n={n} steps={} exact_residual={} paths={paths:?}",
        paths.len(),
        current == expected
    );

    let mut retained = vec![app(app(q_body.clone(), iterator), d.clone()), r.clone()];
    let right_continuation = app(q.clone(), h.clone());
    for level in (1..=n).rev() {
        let lower = app(app(tower(level - 1), ss.clone()), q_body.clone());
        let generated = app(app(q_body.clone(), lower.clone()), d.clone());
        let mut active = app(app(lower, d.clone()), generated.clone());
        for suffix in &retained {
            active = app(active, suffix.clone());
        }
        let expected = app(app(Term::S, active), right_continuation.clone());
        let mut drain_paths = Vec::new();
        for _ in 0..4 {
            let Some(address) = current.redexes(Order::LeftOuter).into_iter().next() else {
                break;
            };
            drain_paths.push(path(&address));
            let Ok(Some(next)) = current.step(Order::LeftOuter, LEAF_CAP) else {
                break;
            };
            current = next;
        }
        println!(
            "b02_positive_iterator_drain frames={frames:?} starting_n={n} level={level} steps={} exact_residual={} paths={drain_paths:?}",
            drain_paths.len(),
            current == expected
        );
        assert_eq!(current, expected);
        retained.insert(0, generated);
    }

    let active_d = app(app(ss.clone(), p), q_body.clone());
    let activated = app(
        app(q_body.clone(), active_d.clone()),
        app(app(ss.clone(), q_body.clone()), active_d),
    );
    let mut active = app(activated, d.clone());
    for suffix in &retained {
        active = app(active, suffix.clone());
    }
    let zero_expected = app(app(Term::S, active), right_continuation);
    let mut zero_paths = Vec::new();
    for _ in 0..5 {
        let Some(address) = current.redexes(Order::LeftOuter).into_iter().next() else {
            break;
        };
        zero_paths.push(path(&address));
        let Ok(Some(next)) = current.step(Order::LeftOuter, LEAF_CAP) else {
            break;
        };
        current = next;
    }
    println!(
        "b02_zero_active_iterator_drain frames={frames:?} starting_n={n} steps={} exact_residual={} paths={zero_paths:?}",
        zero_paths.len(),
        current == zero_expected
    );
    assert_eq!(zero_paths.len(), 5);
    assert_eq!(current, zero_expected);
    let base_p = app(ss.clone(), ss.clone());
    let base_d = app(app(ss.clone(), base_p), q_body.clone());
    let base = app(
        app(q_body.clone(), base_d.clone()),
        app(app(ss.clone(), q_body.clone()), base_d),
    );
    let fixed_offset = spine_arity(&base) + 3;
    let mut spine_decodes = Vec::new();
    let mut postzero_paths = Vec::new();
    for step in 0..=16 {
        if let Some(active) = current.at(&[Side::L, Side::R]) {
            let active_spine = spine_arity(active);
            let decoded = active_spine.checked_sub(fixed_offset);
            let next_redex = active
                .redexes(Order::LeftOuter)
                .first()
                .map(|address| path(address));
            let profile = active
                .redexes(Order::LeftOuter)
                .first()
                .and_then(|address| active.at(address))
                .and_then(root_args)
                .map(|(x, y, z)| (spine_arity(x), spine_arity(y), spine_arity(z)));
            spine_decodes.push((step, active_spine, decoded, next_redex, profile));
        }
        if step == 16 {
            break;
        }
        let Some(address) = current.redexes(Order::LeftOuter).into_iter().next() else {
            break;
        };
        postzero_paths.push(path(&address));
        let Ok(Some(next)) = current.step(Order::LeftOuter, LEAF_CAP) else {
            break;
        };
        current = next;
    }
    println!(
        "b02_archive_postzero_trace frames={frames:?} code=q_body starting_n={n} steps={} paths={postzero_paths:?} active_spine_and_fixed_endpoint_decode={spine_decodes:?} leaves={}",
        postzero_paths.len(),
        current.leaves().expect("bounded finite term")
    );
    assert_eq!(postzero_paths.len(), 16);
    assert_eq!(spine_decodes.first().and_then(|entry| entry.2), Some(n));
    let after_two = spine_decodes.get(2).and_then(|entry| entry.2);
    if frames.is_empty() {
        assert!(spine_decodes.iter().skip(7).all(|entry| entry.2.is_some()));
        let expected = n.checked_sub(1);
        assert_eq!(
            after_two, expected,
            "A A body should lower the spine index by one"
        );
        assert_eq!(spine_decodes.get(3).and_then(|entry| entry.2), Some(n));
        assert_eq!(spine_decodes.get(7).and_then(|entry| entry.2), Some(n + 1));
    } else {
        assert_ne!(after_two, Some(n));
    }
}

fn apply_args(mut term: Term, args: &[Term]) -> Term {
    for arg in args {
        term = app(term, arg.clone());
    }
    term
}

fn direct_zero_active_residual(n: usize, argument: &Term) -> (Term, Term, Vec<Term>) {
    let b = app(Term::S, Term::S);
    let a = app(app(Term::S, b.clone()), b.clone());
    let code = app(a.clone(), a);
    let q = app(code, b.clone());
    let p = app(b.clone(), b.clone());
    let d = app(app(b.clone(), p), q.clone());
    let base = app(
        app(q.clone(), d.clone()),
        app(app(b.clone(), q.clone()), d.clone()),
    );
    let mut history = Vec::with_capacity(n);
    for level in 0..n {
        let lower = app(app(tower(level), b.clone()), q.clone());
        history.push(app(app(q.clone(), lower), argument.clone()));
    }
    let residual = apply_args(
        base.clone(),
        &[vec![argument.clone()], history.clone()].concat(),
    );
    (residual, base, history)
}

fn scan_direct_aa_zero_residual(n: usize) -> (Vec<Option<isize>>, Vec<Term>) {
    let head_kernel = lemora_pure_s::symbolic::head_shield_algebra().unwrap();
    let b = app(Term::S, Term::S);
    let argument = b.clone();
    let (mut current, base, history) = direct_zero_active_residual(n, &argument);
    let code = {
        let a = app(app(Term::S, b.clone()), b.clone());
        app(a.clone(), a)
    };
    let q = app(code, b.clone());
    let p = app(b.clone(), b.clone());
    let d = app(app(b.clone(), p.clone()), q.clone());
    let e = app(app(b.clone(), q.clone()), d.clone());
    let ba = app(b.clone(), {
        let a = app(app(Term::S, b.clone()), b.clone());
        a
    });
    let a = app(app(Term::S, b.clone()), b.clone());
    let u = app(app(a.clone(), ba.clone()), b.clone());
    let v = app(app(a, b.clone()), u.clone());
    let r = app(app(u.clone(), v), d.clone());
    let w = app(app(b.clone(), p), u.clone());
    let u1 = app(
        app(app(b.clone(), ba.clone()), app(b.clone(), ba.clone())),
        b.clone(),
    );
    let q6 = app(
        app(u1, w.clone()),
        app(app(b.clone(), u.clone()), w.clone()),
    );
    let x = app(b.clone(), ba.clone());
    let u2 = app(app(app(Term::S, x.clone()), app(ba, x)), b.clone());
    let q7 = app(
        app(u2, w.clone()),
        app(app(b.clone(), u.clone()), w.clone()),
    );
    let endpoint = apply_args(
        app(app(u.clone(), w.clone()), app(app(b, u), w)),
        &[
            vec![d.clone(), r.clone(), e.clone(), argument.clone()],
            history.clone(),
        ]
        .concat(),
    );
    let suffix = &[vec![d, r, e, argument], history].concat();
    let endpoint13 = apply_args(q6, suffix);
    let endpoint14 = apply_args(q7, suffix);
    let fixed_offset = spine_arity(&base) + 1;
    let mut offsets = Vec::with_capacity(65);
    let mut paths = Vec::with_capacity(64);
    let mut active_cores = Vec::with_capacity(53);
    let mut head_kernel_acceptances = Vec::with_capacity(53);
    let mut qqq_membership = Vec::with_capacity(53);
    for step in 0..=64 {
        let index = spine_arity(&current)
            .checked_sub(fixed_offset)
            .map(|value| value as isize - n as isize);
        offsets.push(index);
        if step == 12 {
            assert_eq!(current, endpoint, "Lean's exact twelve-step residual");
            assert_eq!(index, Some(3));
        }
        if step == 13 {
            assert_eq!(current, endpoint13, "Lean's exact thirteen-step residual");
            assert_eq!(index, Some(3));
        }
        if step == 14 {
            assert_eq!(current, endpoint14, "Lean's exact fourteen-step residual");
            assert_eq!(index, Some(2));
        }
        if (12..=64).contains(&step) {
            let active = strip_right_args(&current, n + 4).clone();
            assert!(
                !lemora_pure_s::symbolic::normalizes(&active),
                "the pinned Waldmann automaton unexpectedly accepts active core at step {step}"
            );
            head_kernel_acceptances
                .push(head_kernel.accept[automaton_state(&active, &head_kernel)]);
            qqq_membership.push(lemora_pure_s::symbolic::qqq(&active));
            active_cores.push(active);
        }
        if step == 64 {
            break;
        }
        let Some(address) = current.redexes(Order::LeftOuter).into_iter().next() else {
            break;
        };
        paths.push(path(&address));
        let Ok(Some(next)) = current.step(Order::LeftOuter, LEAF_CAP) else {
            break;
        };
        current = next;
    }
    assert_eq!(paths.len(), 64);
    assert!(offsets.iter().skip(7).all(Option::is_some));
    println!(
        "b02_direct_AA_zero_residual n={n} steps={} offsets={offsets:?} paths={paths:?} leaves={}",
        paths.len(),
        current.leaves().expect("bounded finite term")
    );
    println!(
        "b02_AA_head_kernel n={n} accepted={}/{} qqq={}/{}",
        head_kernel_acceptances.iter().filter(|&&a| a).count(),
        head_kernel_acceptances.len(),
        qqq_membership.iter().filter(|&&q| q).count(),
        qqq_membership.len()
    );
    assert!(
        qqq_membership.iter().all(|&is_qqq| is_qqq),
        "every sampled active core should satisfy the QQQ criterion"
    );
    (offsets, active_cores)
}

fn main() {
    let horizon = std::env::args()
        .nth(1)
        .map(|arg| arg.parse().expect("horizon must be an integer"))
        .unwrap_or(64);
    trace_zero_wait(&[], horizon);
    trace_zero_wait(&[0], horizon);
    check_positive_frame_with_suffix(&[], 0);
    check_positive_frame_with_suffix(&[0], 1);
    check_zero_wait_positive_archive(&[], 0);
    check_zero_wait_positive_archive(&[0], 1);
    for n in 0..=3 {
        check_zero_wait_positive_archive_push(&[], n);
    }
    check_zero_wait_positive_archive_push(&[0], 1);
    let mut reference_offsets = None;
    let mut reference_cores = None;
    for n in 0..=8 {
        let (offsets, cores) = scan_direct_aa_zero_residual(n);
        if n == 0 {
            reference_cores = Some(cores);
        } else {
            if n == 2 {
                reference_offsets = Some(offsets.clone());
            }
            if n > 2 {
                assert_eq!(
                    offsets.as_slice(),
                    reference_offsets.as_ref().unwrap().as_slice()
                );
            }
            assert_eq!(
                cores.as_slice(),
                reference_cores.as_ref().unwrap().as_slice(),
                "complete active term should be independent of n from steps 12 to 64"
            );
        }
    }
    println!("b02_AA_active_core levels=0..8 observations=12..64 exact_equal=true non_normalizing_by_pinned_automaton=53/53");
}

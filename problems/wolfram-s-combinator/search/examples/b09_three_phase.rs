//! B09 experiment: exact future-state transformers for the three-phase
//! protected skeleton described in B09_THREE_PHASE_SKELETON.md.
//!
//! Run with:
//!   cargo run --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
//!     --example b09_three_phase

use lemora_pure_s::{app, zachos_seed, Automaton, ConfigStates, Order, Term};
use std::collections::{HashSet, VecDeque};

fn y() -> Term {
    app(app(Term::S, Term::S), Term::S)
}

fn p(w: Term) -> Term {
    app(app(app(Term::S, Term::S), y()), w)
}

fn r1(u: Term, v: Term) -> Term {
    app(app(Term::S, u), app(y(), v))
}

fn r2(u: Term, v: Term, w: Term) -> Term {
    app(app(Term::S, u), app(app(Term::S, v), app(Term::S, w)))
}

fn p2_y(d: Term) -> Term {
    app(app(Term::S, Term::S), app(Term::S, d))
}

fn p2(d: Term, w: Term) -> Term {
    app(app(app(Term::S, Term::S), p2_y(d.clone())), w)
}

fn p2_r1(d: Term, w: Term) -> Term {
    app(app(Term::S, w.clone()), app(p2_y(d), w))
}

fn chain_y(depth: usize, d: Term) -> Term {
    let mut y = app(Term::S, d);
    for _ in 0..depth {
        y = app(app(Term::S, Term::S), y);
    }
    y
}

fn chain(depth: usize, d: Term, w: Term) -> Term {
    app(app(app(Term::S, Term::S), chain_y(depth, d)), w)
}

fn exact_p2_formula(a: &Automaton, d: &Term, w: &Term) -> Vec<bool> {
    let mut s = vec![false; a.accept.len()];
    s[a.leaf] = true;
    let vd = eval_set(a, d);
    let vw = eval_set(a, w);
    let ss = combine(a, &s, &s);
    let sd = combine(a, &s, &vd);
    let y = combine(a, &ss, &sd);
    let pre = combine(a, &combine(a, &ss, &y), &vw);
    let post = eval_set(a, &p2_r1(d.clone(), w.clone()));
    union(pre, &post)
}

fn exact_chain_formula(a: &Automaton, depth: usize, d: &Term, w: &Term) -> Vec<bool> {
    if depth == 0 {
        return eval_set(a, &chain(depth, d.clone(), w.clone()));
    }
    let mut s = vec![false; a.accept.len()];
    s[a.leaf] = true;
    let vd = eval_set(a, d);
    let vw = eval_set(a, w);
    let ss = combine(a, &s, &s);
    let mut y_states = vec![false; a.accept.len()];
    for (qd, present) in vd.iter().enumerate() {
        if *present {
            let mut one = vec![false; a.accept.len()];
            one[qd] = true;
            let mut qy = combine(a, &s, &one);
            for _ in 0..depth {
                qy = combine(a, &ss, &qy);
            }
            y_states[qy.iter().position(|present| *present).expect("singleton image")] = true;
        }
    }
    let pre = combine(a, &combine(a, &ss, &y_states), &vw);
    let left = combine(a, &s, &vw);
    let post = combine(a, &left, &exact_chain_formula(a, depth - 1, d, w));
    union(pre, &post)
}

fn subset_mask(states: &[bool]) -> usize {
    states.iter().enumerate().fold(0, |mask, (q, yes)| mask | ((*yes as usize) << q))
}

fn mask_subset(mask: usize, n: usize) -> Vec<bool> {
    (0..n).map(|q| (mask & (1 << q)) != 0).collect()
}

// Literal finite table for the recursive chain transformer. Entry (A,B) is
// the exact state set of P_n for slot summaries A and B. The P_0 row is the
// inherited one-phase formula; subsequent rows use the Lean recurrence.
fn finite_chain_tables(a: &Automaton, max_depth: usize) -> Vec<Vec<Vec<bool>>> {
    let n = a.accept.len();
    let subset_count = 1usize << n;
    let mut s = vec![false; n];
    s[a.leaf] = true;
    let ss = combine(a, &s, &s);
    let mut tables = Vec::with_capacity(max_depth + 1);
    let mut base = vec![vec![false; n]; subset_count * subset_count];
    for am in 0..subset_count {
        let av = mask_subset(am, n);
        for bm in 0..subset_count {
            let bv = mask_subset(bm, n);
            let y = combine(a, &s, &av);
            let pre = combine(a, &combine(a, &ss, &y), &bv);
            let sdw = combine(a, &combine(a, &s, &av), &bv);
            let post = combine(a, &combine(a, &s, &bv), &sdw);
            base[am | (bm << n)] = union(pre, &post);
        }
    }
    tables.push(base);
    for depth in 0..max_depth {
        let mut next = vec![vec![false; n]; subset_count * subset_count];
        for am in 0..subset_count {
            let av = mask_subset(am, n);
            for bm in 0..subset_count {
                let bv = mask_subset(bm, n);
                let mut y_states = vec![false; n];
                for q in 0..n {
                    if av[q] {
                        let mut singleton = vec![false; n];
                        singleton[q] = true;
                        let mut yq = combine(a, &s, &singleton);
                        for _ in 0..=depth { yq = combine(a, &ss, &yq); }
                        y_states[yq.iter().position(|present| *present).expect("singleton image")] = true;
                    }
                }
                let pre = combine(a, &combine(a, &ss, &y_states), &bv);
                let prev = &tables[depth][am | (bm << n)];
                let post = combine(a, &combine(a, &s, &bv), prev);
                next[am | (bm << n)] = union(pre, &post);
            }
        }
        tables.push(next);
    }
    tables
}

fn table_chain_summary(tables: &[Vec<Vec<bool>>], depth: usize, a: &Automaton,
                       d: &Term, w: &Term) -> Vec<bool> {
    let n = a.accept.len();
    let am = subset_mask(&eval_set(a, d));
    let bm = subset_mask(&eval_set(a, w));
    tables[depth][am | (bm << n)].clone()
}

#[derive(Clone)]
struct ChainYState {
    d_states: Vec<bool>,
    y_map: Vec<usize>,
    table: Vec<Vec<bool>>,
    positive: bool,
}

#[derive(Clone, Default)]
struct BottomUpState {
    d_states: Option<Vec<bool>>,
    is_s: bool,
    is_ss: bool,
    under1: Option<Vec<bool>>,
    chain_y: Option<ChainYState>,
    extended: Option<Vec<bool>>,
}

fn base_chain_table(a: &Automaton) -> Vec<Vec<bool>> {
    finite_chain_tables(a, 0).remove(0)
}

fn update_chain_table(a: &Automaton, previous: &[Vec<bool>], y_map: &[usize]) -> Vec<Vec<bool>> {
    let n = a.accept.len();
    let subset_count = 1usize << n;
    let mut s = vec![false; n];
    s[a.leaf] = true;
    let ss = combine(a, &s, &s);
    let mut next = vec![vec![false; n]; subset_count * subset_count];
    for am in 0..subset_count {
        let av = mask_subset(am, n);
        let mut y_states = vec![false; n];
        for (q, present) in av.iter().enumerate() {
            if *present { y_states[y_map[q]] = true; }
        }
        for bm in 0..subset_count {
            let bv = mask_subset(bm, n);
            let pre = combine(a, &combine(a, &ss, &y_states), &bv);
            let prev = &previous[am | (bm << n)];
            let post = combine(a, &combine(a, &s, &bv), prev);
            next[am | (bm << n)] = union(pre, &post);
        }
    }
    next
}

fn bottom_up_state_inner(a: &Automaton, t: &Term, base_table: &[Vec<bool>]) -> BottomUpState {
    match t {
        Term::S => BottomUpState { d_states: try_eval_set(a, t), is_s: true, ..Default::default() },
        Term::App(left, right) => {
            let n = a.accept.len();
            let l = bottom_up_state_inner(a, left, base_table);
            let r = bottom_up_state_inner(a, right, base_table);
            let d_states = try_eval_set(a, t);
            let under1 = if l.is_s { r.d_states.clone() } else { None };
            let is_ss = l.is_s && r.is_s;

            let chain_y = if l.is_s {
                r.d_states.as_ref().map(|d_states| {
                    let y_map = (0..n).map(|q| a.delta[a.leaf][q]).collect::<Vec<_>>();
                    ChainYState { d_states: d_states.clone(), y_map,
                        table: base_table.to_vec(), positive: false }
                })
            } else if l.is_ss {
                r.chain_y.as_ref().map(|inner| {
                    let ss = a.delta[a.leaf][a.leaf];
                    // Each `SS` layer advances the table recurrence once,
                    // including the first layer above `Y_0`. The base table
                    // belongs to `P_0`; `Y_1` must carry the `P_1` table.
                    let table = update_chain_table(a, &inner.table, &inner.y_map);
                    let y_map = inner.y_map.iter().map(|q| a.delta[ss][*q]).collect::<Vec<_>>();
                    ChainYState { d_states: inner.d_states.clone(), y_map, table, positive: true }
                })
            } else { None };

            let old_shape = old_b09_slots(t).and_then(|slots| {
                slots.iter().all(|slot| try_eval_set(a, slot).is_some())
                    .then(|| exact_formula(a, t))
            });
            let chain_root = l.chain_y.as_ref().and_then(|y| {
                if !y.positive { return None; }
                let w = r.d_states.as_ref()?;
                let n = a.accept.len();
                let am = subset_mask(&y.d_states);
                let bm = subset_mask(w);
                Some(y.table[am | (bm << n)].clone())
            });
            let wrapper = l.under1.as_ref().and_then(|w| r.extended.as_ref().map(|child| {
                let mut s = vec![false; a.accept.len()];
                s[a.leaf] = true;
                combine(a, &combine(a, &s, w), child)
            }));
            let extended = old_shape.or(chain_root).or(wrapper).or_else(|| d_states.clone());
            if let (Some(extension), Some(inherited)) = (&extended, &d_states) {
                assert_eq!(extension, inherited, "overlapping B09 and D summaries differ for {t:?}");
            }
            BottomUpState { d_states, is_s: false, is_ss, under1, chain_y, extended }
        }
    }
}

fn bottom_up_state(a: &Automaton, t: &Term) -> BottomUpState {
    let base = base_chain_table(a);
    bottom_up_state_inner(a, t, &base)
}

fn tower(n: usize) -> Term {
    let b = app(Term::S, Term::S);
    let mut t = app(app(Term::S, b.clone()), b.clone());
    for _ in 0..n {
        t = app(b.clone(), t);
    }
    t
}

fn under1(t: Term) -> Term {
    app(Term::S, t)
}

fn under2(t: Term, u: Term) -> Term {
    app(app(Term::S, t), u)
}

fn eval_set(a: &Automaton, t: &Term) -> Vec<bool> {
    match a.compositional_states(t, 10_000).expect("valid finite algebra") {
        ConfigStates::Exact(v) => v,
        other => panic!("expected exact D summary for {t:?}, got {other:?}"),
    }
}

fn try_eval_set(a: &Automaton, t: &Term) -> Option<Vec<bool>> {
    match a.compositional_states(t, 10_000).expect("valid finite algebra") {
        ConfigStates::Exact(v) => Some(v),
        ConfigStates::Outside | ConfigStates::Budget => None,
    }
}

fn parse_chain_y(t: &Term) -> Option<(usize, &Term)> {
    match t {
        Term::App(head, d) if **head == Term::S => Some((0, d)),
        Term::App(prefix, inner) if **prefix == app(Term::S, Term::S) => {
            let (depth, d) = parse_chain_y(inner)?;
            Some((depth + 1, d))
        }
        _ => None,
    }
}

fn parse_chain(t: &Term) -> Option<(usize, &Term, &Term)> {
    let Term::App(left, w) = t else { return None };
    let Term::App(head, yterm) = left.as_ref() else { return None };
    if **head != app(Term::S, Term::S) { return None }
    let (depth, d) = parse_chain_y(yterm)?;
    Some((depth, d, w))
}

fn old_b09_slots(t: &Term) -> Option<Vec<&Term>> {
    if let Term::App(left, w) = t {
        if **left == app(app(Term::S, Term::S), y()) {
            return Some(vec![w]);
        }
    }
    let Term::App(left, right) = t else { return None };
    let Term::App(head, u) = left.as_ref() else { return None };
    if **head != Term::S { return None }
    if let Term::App(yterm, v) = right.as_ref() {
        if **yterm == y() { return Some(vec![u, v]); }
    }
    if let Term::App(a, b) = right.as_ref() {
        if let (Term::App(hv, v), Term::App(hw, w)) = (a.as_ref(), b.as_ref()) {
            if **hv == Term::S && **hw == Term::S { return Some(vec![u, v, w]); }
        }
    }
    None
}

// Exact recognition/evaluation for the grammar D plus protected chain roots
// and wrappers S w t. Recursive calls are on strict subterms.
fn dchain_states(a: &Automaton, t: &Term) -> Option<Vec<bool>> {
    if let Some(slots) = old_b09_slots(t) {
        if slots.iter().all(|slot| try_eval_set(a, slot).is_some()) {
            return Some(exact_formula(a, t));
        }
    }
    if let Some((depth, d, w)) = parse_chain(t) {
        if try_eval_set(a, d).is_some() && try_eval_set(a, w).is_some() {
            return Some(exact_chain_formula(a, depth, d, w));
        }
    }
    if let Term::App(left, right) = t {
        if let Term::App(head, w) = left.as_ref() {
            if **head == Term::S && try_eval_set(a, w).is_some() {
                let child = dchain_states(a, right)?;
                let mut s = vec![false; a.accept.len()];
                s[a.leaf] = true;
                return Some(combine(a, &combine(a, &s, &try_eval_set(a, w)?), &child));
            }
        }
    }
    if let Some(states) = try_eval_set(a, t) { return Some(states); }
    None
}

fn dchain_reaches_event(a: &Automaton, t: &Term) -> Option<bool> {
    Some(intersects_event(&dchain_states(a, t)?, a))
}

fn combine(a: &Automaton, x: &[bool], z: &[bool]) -> Vec<bool> {
    let mut out = vec![false; a.accept.len()];
    for (i, xi) in x.iter().enumerate() {
        for (j, zj) in z.iter().enumerate() {
            if *xi && *zj {
                out[a.delta[i][j]] = true;
            }
        }
    }
    out
}

fn union(mut a: Vec<bool>, b: &[bool]) -> Vec<bool> {
    for (x, y) in a.iter_mut().zip(b) {
        *x |= *y;
    }
    a
}

fn intersects_event(states: &[bool], a: &Automaton) -> bool {
    states.iter().zip(&a.accept).any(|(reached, accepted)| *reached && *accepted)
}

fn exact_formula(a: &Automaton, t: &Term) -> Vec<bool> {
    let n = a.accept.len();
    let mut s = vec![false; n];
    s[a.leaf] = true;
    let g = a.eval(&y()).expect("valid finite algebra");
    let mut gy = vec![false; n];
    gy[g] = true;
    match t {
        Term::App(l, w) if **l == app(app(Term::S, Term::S), y()) => {
            let vw = eval_set(a, w);
            let ss = combine(a, &s, &s);
            let p0 = combine(a, &combine(a, &ss, &gy), &vw);
            let p1 = combine(a, &combine(a, &s, &vw), &combine(a, &gy, &vw));
            let sw = combine(a, &s, &vw);
            let copies = combine(a, &sw, &sw);
            let p2 = combine(a, &sw, &copies);
            union(union(p0, &p1), &p2)
        }
        Term::App(l, r) => {
            // Recognize the R1 and R2 outer shape with their slot terms.
            if let Term::App(head, u) = l.as_ref() {
                if **head == Term::S {
                    let vu = eval_set(a, u);
                    if let Term::App(yterm, v) = r.as_ref() {
                        if **yterm == y() {
                            let vv = eval_set(a, v);
                            let pre = combine(a, &combine(a, &s, &vu), &combine(a, &gy, &vv));
                            let sv = combine(a, &s, &vv);
                            let post = combine(a, &combine(a, &s, &vu), &combine(a, &sv, &sv));
                            return union(pre, &post);
                        }
                    }
                    if let Term::App(left, right) = r.as_ref() {
                        if let (Term::App(hv, v), Term::App(hw, w)) =
                            (left.as_ref(), right.as_ref())
                        {
                            if **hv == Term::S && **hw == Term::S {
                                let vv = eval_set(a, v);
                                let vw = eval_set(a, w);
                                let su = combine(a, &s, &vu);
                                let sv = combine(a, &s, &vv);
                                let sw = combine(a, &s, &vw);
                                return combine(a, &su, &combine(a, &sv, &sw));
                            }
                        }
                    }
                }
            }
            panic!("unrecognized B09 skeleton: {t:?}")
        }
        _ => panic!("not a B09 skeleton: {t:?}"),
    }
}

fn concrete_future(a: &Automaton, start: &Term, max_states: usize) -> Vec<bool> {
    let mut seen = HashSet::from([start.clone()]);
    let mut queue = VecDeque::from([start.clone()]);
    let mut states = vec![false; a.accept.len()];
    while let Some(t) = queue.pop_front() {
        states[a.eval(&t).expect("valid finite algebra")] = true;
        for path in t.redexes(Order::Breadth) {
            let next = t.contract(&path, usize::MAX).expect("unbounded local term");
            if seen.insert(next.clone()) {
                assert!(seen.len() <= max_states, "unexpectedly large concrete closure");
                queue.push_back(next);
            }
        }
    }
    states
}

fn bounded_prefix_check(a: &Automaton, start: Term, rounds: usize, leaf_cap: usize) -> usize {
    let mut frontier = HashSet::from([start]);
    let mut checked = 0usize;
    for depth in 0..=rounds {
        let mut next_frontier = HashSet::new();
        for t in frontier {
            let summary = exact_formula(a, &t);
            let q = a.eval(&t).expect("valid finite algebra");
            assert!(summary[q], "B09 formula omitted a reached state at depth {depth}");
            checked += 1;
            if depth < rounds {
                for path in t.redexes(Order::Breadth) {
                    if let Ok(u) = t.contract(&path, leaf_cap) {
                        next_frontier.insert(u);
                    }
                }
            }
        }
        frontier = next_frontier;
    }
    checked
}

fn bounded_summary_inclusion(a: &Automaton, start: Term, summary: &[bool], rounds: usize, leaf_cap: usize) -> usize {
    let mut frontier = HashSet::from([start]);
    let mut checked = 0usize;
    for depth in 0..=rounds {
        let mut next_frontier = HashSet::new();
        for t in frontier {
            let q = a.eval(&t).expect("valid finite algebra");
            assert!(summary[q], "B09 summary omitted a reached state at depth {depth}");
            checked += 1;
            if depth < rounds {
                for path in t.redexes(Order::Breadth) {
                    if let Ok(u) = t.contract(&path, leaf_cap) {
                        next_frontier.insert(u);
                    }
                }
            }
        }
        frontier = next_frontier;
    }
    checked
}

fn algebra(n: usize, seed: usize) -> Automaton {
    let leaf = seed % n;
    let mut delta = vec![vec![0; n]; n];
    for i in 0..n {
        for j in 0..n {
            // Several small, unrelated deterministic tables are exercised.
            delta[i][j] = (i * (seed + 1) + j * (seed + 2) + i * j + seed) % n;
        }
    }
    Automaton {
        leaf,
        delta,
        accept: (0..n).map(|q| q == seed % n).collect(),
    }
}

fn main() {
    // Regression for the first chain layer. The two-state algebra has
    // s=0 and rows (1,0),(1,1). With d=w=SS, V(d)=V(w)={1}; the exact P_1
    // summary is {0,1}, while the old bottom-up fold incorrectly reused P_0's
    // table and returned {1}.
    let phase_lag = Automaton {
        leaf: 0,
        delta: vec![vec![1, 0], vec![1, 1]],
        accept: vec![false, false],
    };
    let ss = app(Term::S, Term::S);
    let p1 = chain(1, ss.clone(), ss.clone());
    let p1_exact = exact_chain_formula(&phase_lag, 1, &ss, &ss);
    assert_eq!(p1_exact, vec![true, true]);
    assert_eq!(concrete_future(&phase_lag, &p1, 16), p1_exact);
    assert_eq!(bottom_up_state(&phase_lag, &p1).extended, Some(p1_exact));
    if std::env::args().any(|arg| arg == "--phase-lag-only") {
        println!("first-chain-layer regression passed: exact and bottom-up states are {{0,1}}");
        return;
    }

    let mut components = vec![Term::S];
    for n in 0..=5 {
        let t = tower(n);
        components.push(t.clone());
        components.push(under1(t.clone()));
        components.push(under2(t.clone(), tower((n + 2) % 6)));
    }
    assert!(components.iter().all(|t| t.redexes(Order::Breadth).is_empty()));

    let mut comparisons = 0usize;
    for n in 2..=5 {
        for seed in 0..7 {
            let a = algebra(n, seed);
            for w in &components {
                let t = p(w.clone());
                assert_eq!(exact_formula(&a, &t), concrete_future(&a, &t, 8));
                comparisons += 1;
            }
            for u in &components {
                for v in &components {
                    let x = r1(u.clone(), v.clone());
                    assert_eq!(exact_formula(&a, &x), concrete_future(&a, &x, 8));
                    comparisons += 1;
                    for w in components.iter().step_by(5) {
                        let x = r2(u.clone(), v.clone(), w.clone());
                        assert_eq!(exact_formula(&a, &x), concrete_future(&a, &x, 8));
                        comparisons += 1;
                    }
                }
            }
        }
    }

    let p2_components = components.iter().take(12).cloned().collect::<Vec<_>>();
    let mut chain_comparisons = 0usize;
    let mut recognizer_comparisons = 0usize;
    let mut bottom_up_comparisons = 0usize;
    for n in 2..=5 {
        for seed in 0..7 {
            let a = algebra(n, seed);
            let finite_tables = finite_chain_tables(&a, 7);
            for depth in 0..=7 {
                for d in &p2_components {
                    for w in &p2_components {
                        let t = chain(depth, d.clone(), w.clone());
                        let summary = exact_chain_formula(&a, depth, d, w);
                        assert_eq!(table_chain_summary(&finite_tables, depth, &a, d, w), summary,
                            "finite table depth={depth}, algebra={n}/{seed}, d={d:?}, w={w:?}");
                        if d == &p2_components[0] && w == &p2_components[1] {
                            assert_eq!(bottom_up_state(&a, &t).extended.as_ref(), Some(&summary),
                                "bottom-up chain depth={depth}, algebra={n}/{seed}");
                            bottom_up_comparisons += 1;
                            let wrapped = under2(w.clone(), t.clone());
                            let wrapped_states = concrete_future(&a, &wrapped, 64);
                            assert_eq!(bottom_up_state(&a, &wrapped).extended.as_ref(), Some(&wrapped_states),
                                "bottom-up wrapper depth={depth}, algebra={n}/{seed}");
                            bottom_up_comparisons += 1;
                        }
                        let concrete = concrete_future(&a, &t, 32);
                        assert_eq!(summary, concrete,
                            "chain depth={depth}, algebra={n}/{seed}, d={d:?}, w={w:?}");
                        assert_eq!(intersects_event(&summary, &a), intersects_event(&concrete, &a));
                        assert_eq!(dchain_states(&a, &t).as_ref(), Some(&summary));
                        assert_eq!(dchain_reaches_event(&a, &t), Some(intersects_event(&concrete, &a)));
                        chain_comparisons += 1;
                        recognizer_comparisons += 1;
                        let wrapped = under2(w.clone(), t.clone());
                        let wrapped_summary = concrete_future(&a, &wrapped, 64);
                        assert_eq!(dchain_states(&a, &wrapped).as_ref(), Some(&wrapped_summary), "wrapped={wrapped:?}, w={w:?}, inner={t:?}");
                        assert_eq!(dchain_reaches_event(&a, &wrapped), Some(intersects_event(&wrapped_summary, &a)));
                        recognizer_comparisons += 1;
                    }
                }
            }
        }
    }

    let mut p2_comparisons = 0usize;
    for n in 2..=5 {
        for seed in 0..7 {
            let a = algebra(n, seed);
            for d in &p2_components {
                for w in &p2_components {
                    let t = p2(d.clone(), w.clone());
                    assert_eq!(exact_p2_formula(&a, d, w), concrete_future(&a, &t, 8));
                    p2_comparisons += 1;
                }
            }
        }
    }

    // The parser also covers the original protected roots and their regular
    // underapplied wrappers, with the same event decision interface.
    for n in 2..=5 {
        for seed in 0..7 {
            let a = algebra(n, seed);
            let old_roots = [p(tower(1)), r1(tower(1), under1(tower(2))),
                r2(tower(1), tower(2), under1(tower(3)))];
            for root in old_roots {
                let summary = concrete_future(&a, &root, 32);
                assert_eq!(dchain_states(&a, &root).as_ref(), Some(&summary));
                assert_eq!(bottom_up_state(&a, &root).extended.as_ref(), Some(&summary));
                bottom_up_comparisons += 1;
                assert_eq!(dchain_reaches_event(&a, &root), Some(intersects_event(&summary, &a)));
                recognizer_comparisons += 1;
                let wrapped = under2(under1(tower(0)), root);
                let summary = concrete_future(&a, &wrapped, 64);
                assert_eq!(dchain_states(&a, &wrapped).as_ref(), Some(&summary));
                assert_eq!(dchain_reaches_event(&a, &wrapped), Some(intersects_event(&summary, &a)));
                recognizer_comparisons += 1;
            }
        }
    }

    // A nonnormalizing D slot exercises its inherited exact future summary.
    // This bounded trace can refute the formula but cannot prove completeness.
    let z = zachos_seed();
    let a = algebra(5, 3);
    let mixed = under2(tower(1), z.clone());
    let mut bounded_terms = 0usize;
    for start in [p(z.clone()), r1(z.clone(), mixed.clone()), r2(z.clone(), mixed.clone(), tower(2))] {
        bounded_terms += bounded_prefix_check(&a, start, 8, 400);
    }
    let p2_start = p2(z.clone(), mixed.clone());
    let p2_summary = exact_p2_formula(&a, &zachos_seed(), &under2(tower(1), zachos_seed()));
    let p2_bounded = bounded_summary_inclusion(&a, p2_start, &p2_summary, 8, 400);
    let mut chain_bounded = 0usize;
    for depth in 0..=4 {
        let start = chain(depth, zachos_seed(), under2(tower(1), zachos_seed()));
        let summary = exact_chain_formula(&a, depth, &zachos_seed(), &under2(tower(1), zachos_seed()));
        chain_bounded += bounded_summary_inclusion(&a, start, &summary, 8, 800);
    }
    let nonnormalizing = [
        (z.clone(), under1(z.clone())),
        (under2(tower(0), z.clone()), under2(tower(1), z.clone())),
        (under2(z.clone(), tower(2)), under1(under2(tower(1), z.clone()))),
    ];
    let mut extra_nonnormalizing = 0usize;
    for (d, w) in nonnormalizing {
        assert!(try_eval_set(&a, &d).is_some() && try_eval_set(&a, &w).is_some());
        for depth in 0..=3 {
            let start = chain(depth, d.clone(), w.clone());
            let summary = exact_chain_formula(&a, depth, &d, &w);
            assert_eq!(bottom_up_state(&a, &start).extended.as_ref(), Some(&summary),
                "bottom-up nonnormalizing chain depth={depth}, d={d:?}, w={w:?}");
            bottom_up_comparisons += 1;
            extra_nonnormalizing += bounded_summary_inclusion(&a, start, &summary, 6, 800);
        }
    }
    println!("B09 concrete comparisons: {comparisons} three-phase, {p2_comparisons} two-slot, and {chain_comparisons} recursive-chain completions matched complete finite reachability; {recognizer_comparisons} grammar-recognizer/event-decision comparisons and {bottom_up_comparisons} bottom-up product-state checks matched complete closures; bounded eight-round checks covered {bounded_terms} three-phase, {p2_bounded} two-slot, and {chain_bounded} recursive-chain states from nonnormalizing D slots, plus {extra_nonnormalizing} six-round states from further nonnormalizing compositions (bounded evidence only).\n");
}

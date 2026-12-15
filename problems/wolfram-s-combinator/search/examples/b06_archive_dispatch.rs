//! Replay the archive-frame / tower-selector composition from B06ArchiveDispatch.lean.
//!
//! A retained frame S T_n T_(n+1), applied to S x, first becomes
//! T_n (S x) (T_(n+1) (S x)). The A02 selector then gives a distinct
//! zero/positive head residual under strict leftmost-outermost reduction.

use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum Expr {
    S,
    Var(u8),
    App(Box<Expr>, Box<Expr>),
}

const B06_THREE_STATE_SELECTED_TABLE: [u8; 9] = [1, 0, 2, 2, 1, 1, 2, 0, 2];
const B06_THREE_STATE_DISPATCH_TABLE: [u8; 9] = [2, 1, 1, 1, 0, 0, 0, 0, 0];
const B06_THREE_STATE_STABLE_DISPATCH_TABLE: [u8; 9] = [2, 0, 1, 1, 0, 1, 0, 0, 0];
const B06_THREE_STATE_CONTEXT_STABLE_TABLE: [u8; 9] = [1, 0, 0, 1, 2, 2, 0, 0, 0];

#[derive(Clone, Copy)]
enum ObserverNode {
    S,
    App(usize, usize),
}

fn observer_postorder(term: &Expr, nodes: &mut Vec<ObserverNode>) -> usize {
    let node = match term {
        Expr::S => ObserverNode::S,
        Expr::Var(_) => panic!("closed observer input"),
        Expr::App(left, right) => {
            let left = observer_postorder(left, nodes);
            let right = observer_postorder(right, nodes);
            ObserverNode::App(left, right)
        }
    };
    let index = nodes.len();
    nodes.push(node);
    index
}

fn observer_eval_postorder(
    nodes: &[ObserverNode],
    root: usize,
    s_state: u8,
    table: &[u8; 9],
    states: &mut Vec<u8>,
) -> u8 {
    states.clear();
    for node in nodes {
        let state = match *node {
            ObserverNode::S => s_state,
            ObserverNode::App(left, right) => {
                table[(usize::from(states[left]) * 3) + usize::from(states[right])]
            }
        };
        states.push(state);
    }
    states[root]
}

fn observer_eval_expr(term: &Expr, s_state: u8, table: &[u8; 9]) -> u8 {
    match term {
        Expr::S => s_state,
        Expr::Var(_) => panic!("closed observer input"),
        Expr::App(left, right) => {
            let left = observer_eval_expr(left, s_state, table);
            let right = observer_eval_expr(right, s_state, table);
            table[(usize::from(left) * 3) + usize::from(right)]
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Shape {
    S,
    Var(u8),
    Hole(usize),
    App(Box<Shape>, Box<Shape>),
}

/// A parallel tree whose leaves retain their source addresses in the input.
/// S-reduction clones these tags along with duplicated subterms.
#[derive(Clone, Debug, Eq, PartialEq)]
enum AncestryExpr {
    S(String),
    Var(u8, String),
    App(Box<AncestryExpr>, Box<AncestryExpr>),
}

fn ancestry_tag(term: &Expr, source: &str) -> AncestryExpr {
    match term {
        Expr::S => AncestryExpr::S(source.to_string()),
        Expr::Var(value) => AncestryExpr::Var(*value, source.to_string()),
        Expr::App(left, right) => AncestryExpr::App(
            Box::new(ancestry_tag(left, &format!("{source}L"))),
            Box::new(ancestry_tag(right, &format!("{source}R"))),
        ),
    }
}

fn ancestry_erase(term: &AncestryExpr) -> Expr {
    match term {
        AncestryExpr::S(_) => Expr::S,
        AncestryExpr::Var(value, _) => Expr::Var(*value),
        AncestryExpr::App(left, right) => app(ancestry_erase(left), ancestry_erase(right)),
    }
}

fn ancestry_root_contract(term: &AncestryExpr) -> Option<AncestryExpr> {
    let AncestryExpr::App(left, z) = term else {
        return None;
    };
    let AncestryExpr::App(left_left, y) = left.as_ref() else {
        return None;
    };
    let AncestryExpr::App(head, x) = left_left.as_ref() else {
        return None;
    };
    if !matches!(head.as_ref(), AncestryExpr::S(_)) {
        return None;
    }
    Some(AncestryExpr::App(
        Box::new(AncestryExpr::App(x.clone(), z.clone())),
        Box::new(AncestryExpr::App(y.clone(), z.clone())),
    ))
}

fn ancestry_lo_step(term: &AncestryExpr) -> Option<(AncestryExpr, String)> {
    if let Some(next) = ancestry_root_contract(term) {
        return Some((next, String::new()));
    }
    let AncestryExpr::App(left, right) = term else {
        return None;
    };
    if let Some((next_left, address)) = ancestry_lo_step(left) {
        return Some((
            AncestryExpr::App(Box::new(next_left), right.clone()),
            format!("L{address}"),
        ));
    }
    ancestry_lo_step(right).map(|(next_right, address)| {
        (
            AncestryExpr::App(left.clone(), Box::new(next_right)),
            format!("R{address}"),
        )
    })
}

fn ancestry_at_address<'a>(mut term: &'a AncestryExpr, address: &str) -> &'a AncestryExpr {
    for side in address.chars() {
        let AncestryExpr::App(left, right) = term else {
            panic!("invalid ancestry address {address}");
        };
        term = match side {
            'L' => left,
            'R' => right,
            _ => panic!("invalid ancestry address {address}"),
        };
    }
    term
}

fn ancestry_leaf_sources(term: &AncestryExpr, sources: &mut Vec<String>) {
    match term {
        AncestryExpr::S(source) => sources.push(format!("S@{source}")),
        AncestryExpr::Var(value, source) => sources.push(format!("v{value}@{source}")),
        AncestryExpr::App(left, right) => {
            ancestry_leaf_sources(left, sources);
            ancestry_leaf_sources(right, sources);
        }
    }
}

fn ancestry_sources_under(sources: &[String], roots: &[String]) -> usize {
    sources
        .iter()
        .filter(|source| {
            let (_, path) = source.split_once('@').expect("source tag has an address");
            roots.iter().any(|root| path.starts_with(root))
        })
        .count()
}

fn replay_with_ancestry(term: &Expr, steps: usize) -> (Expr, AncestryExpr) {
    let mut ordinary = term.clone();
    let mut ancestry = ancestry_tag(term, "");
    for _ in 0..steps {
        let (next, address) =
            lo_step_with_address(&ordinary).expect("ordinary trace remains reducible");
        let (tagged_next, tagged_address) =
            ancestry_lo_step(&ancestry).expect("tagged trace remains reducible");
        assert_eq!(tagged_address, address, "tagged LO address agrees");
        assert_eq!(ancestry_erase(&tagged_next), next, "tag erasure is exact");
        ordinary = next;
        ancestry = tagged_next;
    }
    (ordinary, ancestry)
}

fn app(left: Expr, right: Expr) -> Expr {
    Expr::App(Box::new(left), Box::new(right))
}

fn apply(head: Expr, args: impl IntoIterator<Item = Expr>) -> Expr {
    args.into_iter().fold(head, app)
}

fn b() -> Expr {
    app(Expr::S, Expr::S)
}

fn tower(n: usize) -> Expr {
    let b = b();
    let mut result = apply(Expr::S, [b.clone(), b.clone()]);
    for _ in 0..n {
        result = app(b.clone(), result);
    }
    result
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

fn expr_at_address<'a>(mut term: &'a Expr, address: &str) -> &'a Expr {
    for side in address.chars() {
        let Expr::App(left, right) = term else {
            panic!("invalid redex address {address}");
        };
        term = match side {
            'L' => left,
            'R' => right,
            _ => panic!("invalid redex address {address}"),
        };
    }
    term
}

fn lo_step(term: &Expr) -> Option<Expr> {
    if let Some(next) = root_contract(term) {
        return Some(next);
    }
    let Expr::App(left, right) = term else {
        return None;
    };
    if let Some(next_left) = lo_step(left) {
        return Some(app(next_left, (**right).clone()));
    }
    lo_step(right).map(|next_right| app((**left).clone(), next_right))
}

fn lo_step_with_address(term: &Expr) -> Option<(Expr, String)> {
    if let Some(next) = root_contract(term) {
        return Some((next, String::new()));
    }
    let Expr::App(left, right) = term else {
        return None;
    };
    if let Some((next_left, address)) = lo_step_with_address(left) {
        return Some((app(next_left, (**right).clone()), format!("L{address}")));
    }
    lo_step_with_address(right)
        .map(|(next_right, address)| (app((**left).clone(), next_right), format!("R{address}")))
}

fn redex_arguments_at<'a>(term: &'a Expr, address: &str) -> Option<(&'a Expr, &'a Expr, &'a Expr)> {
    let mut redex = term;
    for direction in address.chars() {
        let Expr::App(left, right) = redex else {
            return None;
        };
        redex = match direction {
            'L' => left,
            'R' => right,
            _ => return None,
        };
    }
    let Expr::App(function, z) = redex else {
        return None;
    };
    let Expr::App(function, y) = function.as_ref() else {
        return None;
    };
    let Expr::App(head, x) = function.as_ref() else {
        return None;
    };
    if **head != Expr::S {
        return None;
    }
    Some((x, y, z))
}

fn leaves(term: &Expr) -> usize {
    match term {
        Expr::S | Expr::Var(_) => 1,
        Expr::App(left, right) => leaves(left) + leaves(right),
    }
}

fn occurrences(term: &Expr, var: u8) -> usize {
    match term {
        Expr::S => 0,
        Expr::Var(found) => usize::from(*found == var),
        Expr::App(left, right) => occurrences(left, var) + occurrences(right, var),
    }
}

fn subterm_occurrences(term: &Expr, needle: &Expr) -> usize {
    usize::from(term == needle)
        + match term {
            Expr::S | Expr::Var(_) => 0,
            Expr::App(left, right) => {
                subterm_occurrences(left, needle) + subterm_occurrences(right, needle)
            }
        }
}

fn collect_subterm_paths(term: &Expr, needle: &Expr, path: &str, paths: &mut Vec<String>) {
    if term == needle {
        paths.push(if path.is_empty() {
            "ε".to_string()
        } else {
            path.to_string()
        });
    }
    if let Expr::App(left, right) = term {
        collect_subterm_paths(left, needle, &format!("{path}L"), paths);
        collect_subterm_paths(right, needle, &format!("{path}R"), paths);
    }
}

fn head_var(term: &Expr) -> Option<u8> {
    let mut head = term;
    while let Expr::App(left, _) = head {
        head = left;
    }
    match head {
        Expr::Var(v) => Some(*v),
        Expr::S | Expr::App(_, _) => None,
    }
}

fn spine_arity(term: &Expr) -> usize {
    let mut arity = 0;
    let mut cursor = term;
    while let Expr::App(left, _) = cursor {
        arity += 1;
        cursor = left;
    }
    arity
}

fn spine_argument_leaf_counts(term: &Expr) -> Vec<usize> {
    let mut counts = Vec::new();
    let mut cursor = term;
    while let Expr::App(left, right) = cursor {
        counts.push(leaves(right));
        cursor = left;
    }
    counts.reverse();
    counts
}

fn spine_arguments(term: &Expr) -> Vec<&Expr> {
    let mut arguments = Vec::new();
    let mut cursor = term;
    while let Expr::App(left, right) = cursor {
        arguments.push(right.as_ref());
        cursor = left;
    }
    arguments.reverse();
    arguments
}

/// Summarize the head and arity along repeated first-spine-argument descent.
/// This is a compact invariant-discovery diagnostic, not a decoder.
fn first_argument_spine_signature(term: &Expr, depth: usize) -> String {
    let mut cursor = term;
    let mut signature = Vec::new();
    for _ in 0..depth {
        let mut head = cursor;
        while let Expr::App(left, _) = head {
            head = left;
        }
        let kind = match head {
            Expr::S => 'S',
            Expr::Var(_) => 'V',
            Expr::App(_, _) => unreachable!("spine head cannot be an application"),
        };
        let arguments = spine_arguments(cursor);
        signature.push(format!("{kind}{}", arguments.len()));
        let Some(first) = arguments.first() else {
            break;
        };
        cursor = first;
    }
    signature.join("/")
}

/// Record each stored spine operand's first-argument signature. This
/// refinement tests whether the active spine carries enough control shape to
/// predict the next coarse state without inspecting the full payload trees.
fn spine_operand_signature(term: &Expr) -> String {
    let arguments = spine_arguments(term);
    let operands = arguments
        .iter()
        .map(|argument| first_argument_spine_signature(argument, 4))
        .collect::<Vec<_>>();
    format!("{}[{}]", arguments.len(), operands.join(","))
}

/// Bound the role signature for potentially large payloads while retaining
/// total spine arity and the first eight operand classes.
fn bounded_spine_operand_signature(term: &Expr) -> String {
    let arguments = spine_arguments(term);
    let operands = arguments
        .iter()
        .take(8)
        .map(|argument| first_argument_spine_signature(argument, 4))
        .collect::<Vec<_>>();
    format!("{}[{}]", arguments.len(), operands.join(","))
}

fn replace_spine_argument(term: &Expr, index: usize, replacement: Expr) -> Expr {
    let arguments = spine_arguments(term);
    assert!(index < arguments.len(), "spine argument index out of range");
    let mut head = term;
    while let Expr::App(left, _) = head {
        head = left;
    }
    arguments
        .into_iter()
        .enumerate()
        .fold(head.clone(), |rebuilt, (i, argument)| {
            app(
                rebuilt,
                if i == index {
                    replacement.clone()
                } else {
                    argument.clone()
                },
            )
        })
}

fn truncate_spine(term: &Expr, arity: usize) -> Expr {
    let arguments = spine_arguments(term);
    assert!(arity <= arguments.len(), "spine truncation exceeds arity");
    let mut head = term;
    while let Expr::App(left, _) = head {
        head = left;
    }
    arguments
        .into_iter()
        .take(arity)
        .fold(head.clone(), |rebuilt, argument| {
            app(rebuilt, argument.clone())
        })
}

fn at_address<'a>(mut term: &'a Expr, address: &str) -> &'a Expr {
    for side in address.chars() {
        let Expr::App(left, right) = term else {
            panic!("invalid LO address {address}");
        };
        term = match side {
            'L' => left,
            'R' => right,
            _ => panic!("invalid LO address {address}"),
        };
    }
    term
}

fn replace_at_address(term: &Expr, address: &str, replacement: Expr) -> Expr {
    let Some((side, rest)) = address.split_at_checked(1) else {
        return replacement;
    };
    let Expr::App(left, right) = term else {
        panic!("invalid replacement address {address}");
    };
    match side {
        "L" => app(
            replace_at_address(left, rest, replacement),
            (**right).clone(),
        ),
        "R" => app(
            (**left).clone(),
            replace_at_address(right, rest, replacement),
        ),
        _ => panic!("invalid replacement address {address}"),
    }
}

fn root_redex_argument_leaf_counts(term: &Expr) -> Option<(usize, usize, usize)> {
    let (x, y, z) = root_redex_arguments(term)?;
    Some((leaves(x), leaves(y), leaves(z)))
}

fn root_redex_arguments(term: &Expr) -> Option<(&Expr, &Expr, &Expr)> {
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
    Some((x, y, z))
}

fn shape_of(term: &Expr) -> Shape {
    match term {
        Expr::S => Shape::S,
        Expr::Var(value) => Shape::Var(*value),
        Expr::App(left, right) => Shape::App(Box::new(shape_of(left)), Box::new(shape_of(right))),
    }
}

fn collect_unique_subterms(term: &Expr, found: &mut Vec<Expr>) {
    if found.contains(term) {
        return;
    }
    found.push(term.clone());
    if let Expr::App(left, right) = term {
        collect_unique_subterms(left, found);
        collect_unique_subterms(right, found);
    }
}

fn anti_unify(left: &Expr, right: &Expr, substitutions: &mut Vec<(Expr, Expr, usize)>) -> Shape {
    if left == right {
        return shape_of(left);
    }
    if let (Expr::App(left_l, left_r), Expr::App(right_l, right_r)) = (left, right) {
        return Shape::App(
            Box::new(anti_unify(left_l, right_l, substitutions)),
            Box::new(anti_unify(left_r, right_r, substitutions)),
        );
    }
    if let Some((_, _, hole)) = substitutions
        .iter()
        .find(|(old_left, old_right, _)| old_left == left && old_right == right)
    {
        return Shape::Hole(*hole);
    }
    let hole = substitutions.len();
    substitutions.push((left.clone(), right.clone(), hole));
    Shape::Hole(hole)
}

fn pretty_shape(shape: &Shape, depth: usize) -> String {
    match shape {
        Shape::S => "S".to_string(),
        Shape::Var(value) => format!("v{value}"),
        Shape::Hole(hole) => format!("?h{hole}"),
        Shape::App(left, right) if depth > 0 => format!(
            "({} {})",
            pretty_shape(left, depth - 1),
            pretty_shape(right, depth - 1)
        ),
        Shape::App(_, _) => "…".to_string(),
    }
}

fn pretty_labeled(term: &Expr, labels: &[(&str, &Expr)], depth: usize) -> String {
    if let Some((name, _)) = labels.iter().find(|(_, value)| *value == term) {
        return (*name).to_string();
    }
    match term {
        Expr::S => "S".to_string(),
        Expr::Var(value) => format!("v{value}"),
        Expr::App(left, right) if depth > 0 => format!(
            "({} {})",
            pretty_labeled(left, labels, depth - 1),
            pretty_labeled(right, labels, depth - 1)
        ),
        Expr::App(_, _) => "…".to_string(),
    }
}

fn archive_invoke(n: usize, x: Expr) -> Expr {
    let frame = archive_frame(n);
    app(frame, app(Expr::S, x))
}

fn archive_frame(n: usize) -> Expr {
    apply(Expr::S, [tower(n), tower(n + 1)])
}

fn archive_active(n: usize, payload: Expr) -> Expr {
    app(app(tower(n), payload.clone()), app(tower(n + 1), payload))
}

fn archive_active_prefix(term: &Expr, max_index: usize) -> Option<(usize, Expr)> {
    let args = spine_arguments(term);
    if args.len() < 4 {
        return None;
    }
    for index in 0..=max_index {
        let payload = args[2].clone();
        let active = archive_active(index, payload.clone());
        let expected = spine_arguments(&active);
        if expected.len() <= args.len() && args[..expected.len()] == expected[..] {
            return Some((index, payload));
        }
    }
    None
}

fn archive_active_payload_at_index(term: &Expr, index: usize) -> Option<Expr> {
    let args = spine_arguments(term);
    if args.len() < 4 {
        return None;
    }
    let payload = args[2].clone();
    let active = archive_active(index, payload.clone());
    let expected = spine_arguments(&active);
    if expected.len() <= args.len() && args[..expected.len()] == expected[..] {
        Some(payload)
    } else {
        None
    }
}

fn archive_payload_shape(payload: &Expr, max_level: usize) -> Option<(usize, usize)> {
    let args = spine_arguments(payload);
    if args.len() != 4 {
        return None;
    }
    let count = (0..=max_level).find(|count| spine_arguments(&tower(*count)) == args[..2])?;
    let frame_level = (0..=max_level)
        .find(|level| *args[2] == app(Expr::S, archive_frame(*level)))?;
    Some((count, frame_level))
}

fn archive_active_payload_counter_shape(
    term: &Expr,
    max_level: usize,
) -> Option<(usize, usize)> {
    let payload = archive_active_payload_at_index(term, 2)?;
    archive_payload_shape(&payload, max_level)
}

fn archive_mode_candidates(payload: &Expr, max_level: usize) -> Vec<String> {
    let mut matches = Vec::new();
    let payload_args = spine_arguments(payload);
    if payload_args.len() == 4 {
        for count in 0..=max_level {
            let count_tower = tower(count);
            let tower_args = spine_arguments(&count_tower);
            if tower_args.len() != 2 || payload_args[..2] != tower_args[..] {
                continue;
            }
            for frame_level in 0..=max_level {
                let frame_call = app(Expr::S, archive_frame(frame_level));
                if payload_args[2] == &frame_call {
                    matches.push(format!(
                        "archive_payload_shape(count={count},frame={frame_level},seed_leaves={},seed_prefix={})",
                        leaves(payload_args[3]),
                        pretty_shape(&shape_of(payload_args[3]), 6)
                    ));
                }
            }
        }
    }
    let mut seeds = Vec::new();
    for frame_level in 0..=max_level {
        let frame = archive_frame(frame_level);
        seeds.push((format!("frame({frame_level})"), frame.clone()));
        for seed_level in 0..=max_level {
            seeds.push((
                format!("archive_seed({seed_level},frame={frame_level})"),
                app(tower(seed_level + 1), app(Expr::S, frame.clone())),
            ));
        }
    }
    for count in 0..=max_level {
        for frame_level in 0..=max_level {
            for (seed_name, seed) in &seeds {
                if archive_payload(count, frame_level, seed.clone()) == *payload {
                    matches.push(format!(
                        "payload_counter(count={count},frame={frame_level},seed={seed_name})"
                    ));
                }
            }
        }
    }
    for target in 0..=max_level {
        for a in 0..=max_level {
            for b_level in 0..=max_level {
                for c in 0..=max_level {
                    for levels in [
                        vec![a],
                        vec![a, b_level],
                        vec![a, b_level, c],
                    ] {
                        if archive_tower_stack(&levels, archive_frame(target + 1)) == *payload {
                            matches.push(format!("stack(target={target},levels={levels:?})"));
                        }
                    }
                }
            }
        }
    }
    matches
}

fn zero_endpoint_parts(payload: &Expr) -> (Expr, Expr, Expr, Expr) {
    let seed = app(tower(1), payload.clone());
    let tail = apply(payload.clone(), [app(b(), payload.clone()), seed.clone()]);
    let event = apply(payload.clone(), [seed.clone(), tail.clone()]);
    let endpoint = app(app(seed.clone(), tail.clone()), event.clone());
    (seed, tail, event, endpoint)
}

fn collect_redex_addresses(term: &Expr, path: &str, out: &mut Vec<String>) {
    if root_contract(term).is_some() {
        out.push(path.to_string());
    }
    if let Expr::App(left, right) = term {
        collect_redex_addresses(left, &format!("{path}L"), out);
        collect_redex_addresses(right, &format!("{path}R"), out);
    }
}

fn spine_argument_address(index: usize, arity: usize) -> String {
    assert!(index < arity);
    format!("{}R", "L".repeat(arity - index - 1))
}

/// At the zero-endpoint orbit state, force one contraction in each of the
/// eight retained history arguments before resuming LO. The final caller
/// marker is kept outside the history block.
fn retained_zero_history_alternate_probe(state: &Expr) {
    fn is_closed(term: &Expr) -> bool {
        match term {
            Expr::S => true,
            Expr::Var(_) => false,
            Expr::App(left, right) => is_closed(left) && is_closed(right),
        }
    }
    let closed_probe = is_closed(state);
    println!("retained_zero_history_scan_closed_probe\tclosed={closed_probe}");
    let initial_args = spine_arguments(state);
    const HISTORY_COUNT: usize = 8;
    assert!(initial_args.len() > HISTORY_COUNT);
    let history_start = initial_args.len() - HISTORY_COUNT - 1;
    let active_prefix = initial_args[..history_start].to_vec();
    let mut history_redexes = Vec::new();
    for index in history_start..initial_args.len() - 1 {
        let root = spine_argument_address(index, initial_args.len());
        let mut local = Vec::new();
        collect_redex_addresses(initial_args[index], "", &mut local);
        history_redexes.extend(
            local
                .into_iter()
                .map(|path| (index - history_start, format!("{root}{path}"))),
        );
    }

    let baseline_first_redex = lo_step_with_address(state).map(|(_, address)| address);
    assert_eq!(baseline_first_redex.as_deref(), Some("LLLLLLLLLLLLL"));
    println!("retained_zero_history_baseline_redex\taddress={baseline_first_redex:?}");
    let mut baseline = vec![state.clone()];
    let mut baseline_state = state.clone();
    for _ in 0..32 {
        let Some((next, _)) = lo_step_with_address(&baseline_state) else {
            break;
        };
        baseline_state = next;
        baseline.push(baseline_state.clone());
    }

    let mut prefix_divergences = Vec::new();
    let mut marker_head_events = Vec::new();
    let mut early_stops = Vec::new();
    let mut first_resume_address_mismatches = Vec::new();
    let mut completed = 0usize;
    let mut full_resume_traces = 0usize;
    let mut max_leaves = leaves(state);
    for (history_index, address) in &history_redexes {
        let redex = at_address(state, address);
        let contractum = root_contract(redex).expect("enumerated address is an S redex");
        let mut candidate = replace_at_address(state, address, contractum);
        if closed_probe {
            assert!(is_closed(&candidate), "closed fork at {address}");
        }
        max_leaves = max_leaves.max(leaves(&candidate));
        assert!(leaves(&candidate) <= 250_000, "history fork leaf cap");
        let candidate_args = spine_arguments(&candidate);
        assert!(candidate_args.len() >= history_start);
        assert_eq!(
            candidate_args[..history_start],
            active_prefix,
            "history step moved active prefix"
        );
        let mut changed_prefix_at = None;
        let mut resumed_steps = 0usize;
        let mut stopped_at = None;
        for step in 0..baseline.len() {
            if head_var(&candidate) == Some(1) && spine_arity(&candidate) > 0 {
                marker_head_events.push((address.clone(), step, spine_arity(&candidate)));
                break;
            }
            let expected_args = spine_arguments(&baseline[step]);
            let candidate_args = spine_arguments(&candidate);
            if changed_prefix_at.is_none()
                && (expected_args.len() < history_start
                    || candidate_args.len() < history_start
                    || candidate_args[..history_start] != expected_args[..history_start])
            {
                let first_difference = expected_args[..history_start]
                    .iter()
                    .zip(&candidate_args[..history_start])
                    .position(|(expected, actual)| expected != actual)
                    .expect("prefix mismatch has a differing component");
                changed_prefix_at = Some((
                    *history_index,
                    address.clone(),
                    step,
                    first_difference,
                    leaves(expected_args[first_difference]),
                    leaves(candidate_args[first_difference]),
                ));
            }
            if step + 1 == baseline.len() {
                break;
            }
            let Some((next, selected_address)) = lo_step_with_address(&candidate) else {
                stopped_at = Some(resumed_steps);
                break;
            };
            if step == 0 && Some(selected_address.as_str()) != baseline_first_redex.as_deref() {
                first_resume_address_mismatches.push((address.clone(), selected_address));
            }
            candidate = next;
            if closed_probe {
                assert!(is_closed(&candidate), "closed continuation at {address}");
            }
            resumed_steps += 1;
            max_leaves = max_leaves.max(leaves(&candidate));
            assert!(leaves(&candidate) <= 250_000, "history probe leaf cap");
        }
        if let Some(divergence) = changed_prefix_at {
            prefix_divergences.push(divergence);
        }
        if resumed_steps == 32 {
            full_resume_traces += 1;
        }
        if let Some(stopped_after) = stopped_at {
            early_stops.push((
                *history_index,
                address.clone(),
                stopped_after,
                spine_arity(&candidate),
                leaves(&candidate),
            ));
        }
        completed += 1;
    }
    let baseline_marker_head = baseline
        .iter()
        .position(|term| head_var(term) == Some(1) && spine_arity(term) > 0);
    assert_eq!(history_redexes.len(), 75);
    assert_eq!(completed, 75);
    assert_eq!(full_resume_traces, 75);
    assert!(early_stops.is_empty());
    assert!(marker_head_events.is_empty());
    assert!(first_resume_address_mismatches.is_empty());
    assert_eq!(baseline_marker_head, None);
    assert_eq!(
        prefix_divergences,
        vec![
            (0, "LLLLLLLLRL".to_string(), 1, 6, 44, 56),
            (0, "LLLLLLLLRRR".to_string(), 1, 6, 44, 56),
        ]
    );
    println!(
        "retained_zero_history_alternates\tredexes={}	completed={completed}\tfull_32_step_traces={full_resume_traces}\tlo_resume_steps=32\tfirst_resume_address_mismatches={}\tactive_prefix_changes={}	early_stops={}	marker_head_events={}	baseline_marker_head={baseline_marker_head:?}\tmax_leaves={max_leaves}\tleaf_cap=250000\tfirst_prefix_changes={:?}\tfirst_early_stops={:?}\tfirst_marker_events={:?}",
        history_redexes.len(),
        first_resume_address_mismatches.len(),
        prefix_divergences.len(),
        early_stops.len(),
        marker_head_events.len(),
        prefix_divergences.iter().take(8).collect::<Vec<_>>(),
        early_stops.iter().take(8).collect::<Vec<_>>(),
        marker_head_events.iter().take(8).collect::<Vec<_>>(),
    );
}

fn retained_zero_history_alternate_probe_only() {
    retained_zero_history_alternate_probe_for_marker(Expr::Var(1));
}

fn retained_zero_history_closed_alternates_probe_only() {
    retained_zero_history_alternate_probe_for_marker(app(app(Expr::S, Expr::S), Expr::S));
}

fn retained_zero_history_alternate_probe_for_marker(marker: Expr) {
    let frame = archive_frame(0);
    let payload = app(tower(2), frame.clone());
    let (seed1, tail1, event1, endpoint1) = zero_endpoint_parts(&payload);
    let intermediate1 = apply(app(tower(0), payload.clone()), [tail1.clone()]);
    let predecessor1 = apply(app(tower(1), frame), [tail1.clone()]);
    let first_history = [predecessor1, intermediate1, event1];
    let first_arg = app(b(), payload.clone());
    let (_, retained_tail, retained_event, _) = zero_endpoint_parts(&tail1);
    let retained_intermediate = apply(app(tower(0), tail1.clone()), [retained_tail.clone()]);
    let (_, _, _, endpoint2) = zero_endpoint_parts(&first_arg);
    let predecessor2 = apply(app(tower(1), archive_frame(0)), [first_arg.clone()]);
    let history = [
        predecessor2,
        seed1,
        retained_tail,
        retained_intermediate,
        retained_event,
        first_history[0].clone(),
        first_history[1].clone(),
        first_history[2].clone(),
        marker.clone(),
    ];
    let first = reduce_exactly(apply(endpoint1, [marker.clone()]), 10);
    let expected_first = apply(
        zero_endpoint_parts(&tail1).3,
        first_history.into_iter().chain([marker.clone()]),
    );
    assert_eq!(first, expected_first);
    let second = reduce_exactly(first, 10);
    assert_eq!(second, apply(endpoint2, history.clone()));

    let (_, tail_q, event_q, _) = zero_endpoint_parts(&first_arg);
    let middle_q = apply(app(tower(0), first_arg.clone()), [tail_q.clone()]);
    let copied_middle = apply(payload, [tail_q.clone(), middle_q.clone()]);
    let core = apply(tail_q.clone(), [middle_q, copied_middle, event_q]);
    let after_four = reduce_exactly(second, 4);
    assert_eq!(after_four, apply(core, history));
    retained_zero_history_alternate_probe(&after_four);
}

fn retained_zero_history_closed_replay_probe_only() {
    let frame = archive_frame(0);
    let payload = app(tower(2), frame.clone());
    let (seed1, tail1, event1, endpoint1) = zero_endpoint_parts(&payload);
    let intermediate1 = apply(app(tower(0), payload.clone()), [tail1.clone()]);
    let predecessor1 = apply(app(tower(1), frame), [tail1.clone()]);
    let first_history = [predecessor1, intermediate1, event1];
    let first_arg = app(b(), payload.clone());
    let (_, retained_tail, retained_event, _) = zero_endpoint_parts(&tail1);
    let retained_intermediate = apply(app(tower(0), tail1.clone()), [retained_tail]);
    let (_, _, _, endpoint2) = zero_endpoint_parts(&first_arg);
    let predecessor2 = apply(app(tower(1), archive_frame(0)), [first_arg.clone()]);
    let closed_marker = app(app(Expr::S, Expr::S), Expr::S);
    let history = [
        predecessor2,
        seed1,
        zero_endpoint_parts(&tail1).1,
        retained_intermediate,
        retained_event,
        first_history[0].clone(),
        first_history[1].clone(),
        first_history[2].clone(),
        closed_marker.clone(),
    ];
    let first = reduce_exactly(apply(endpoint1, [closed_marker.clone()]), 10);
    let expected_first = apply(
        zero_endpoint_parts(&tail1).3,
        first_history.into_iter().chain([closed_marker.clone()]),
    );
    assert_eq!(first, expected_first);
    let second = reduce_exactly(first, 10);
    assert_eq!(second, apply(endpoint2, history.clone()));

    let (_, tail_q, event_q, _) = zero_endpoint_parts(&first_arg);
    let middle_q = apply(app(tower(0), first_arg.clone()), [tail_q.clone()]);
    let copied_middle = apply(payload, [tail_q.clone(), middle_q.clone()]);
    let core = apply(tail_q.clone(), [middle_q, copied_middle, event_q]);
    let state = reduce_exactly(second, 4);
    assert_eq!(state, apply(core, history));
    fn is_closed(term: &Expr) -> bool {
        match term {
            Expr::S => true,
            Expr::Var(_) => false,
            Expr::App(left, right) => is_closed(left) && is_closed(right),
        }
    }
    fn first_acceptance<F>(mut term: Expr, mut accepts: F, horizon: usize) -> Option<usize>
    where
        F: FnMut(&Expr) -> bool,
    {
        if accepts(&term) {
            return Some(0);
        }
        for step in 1..=horizon {
            term = lo_step(&term)?;
            if accepts(&term) {
                return Some(step);
            }
        }
        None
    }
    assert!(is_closed(&state));

    let left_address = "LLLLLLLLRL";
    let right_address = "LLLLLLLLRRR";
    let left_redex = at_address(&state, left_address);
    let left_contractum = root_contract(left_redex).expect("left history redex");
    let left_fork = replace_at_address(&state, left_address, left_contractum);
    let right_redex = at_address(&state, right_address);
    let right_contractum = root_contract(right_redex).expect("right history redex");
    let right_fork = replace_at_address(&state, right_address, right_contractum);
    assert!(is_closed(&left_fork) && is_closed(&right_fork));

    let left_leaf_odd = first_acceptance(left_fork.clone(), |t| leaves(t) % 2 == 1, 16);
    let right_leaf_odd = first_acceptance(right_fork.clone(), |t| leaves(t) % 2 == 1, 16);
    let left_spine_odd = first_acceptance(left_fork.clone(), |t| spine_arity(t) % 2 == 1, 16);
    let right_spine_odd = first_acceptance(right_fork.clone(), |t| spine_arity(t) % 2 == 1, 16);

    let left_output = reduce_exactly(left_fork, 16);
    let right_output = reduce_exactly(right_fork, 16);
    assert!(is_closed(&left_output) && is_closed(&right_output));
    assert_ne!(left_output, right_output);
    println!(
        "retained_zero_history_closed_replay\tinitial_leaves={}\tleft_output_leaves={}\tright_output_leaves={}\tinitial_spine_arity={}\tleft_output_spine_arity={}\tright_output_spine_arity={}\tinitial_leaf_odd={}\tleft_output_leaf_odd={}\tright_output_leaf_odd={}\tleft_first_leaf_odd={left_leaf_odd:?}\tright_first_leaf_odd={right_leaf_odd:?}\tleft_first_spine_odd={left_spine_odd:?}\tright_first_spine_odd={right_spine_odd:?}\tlo_steps_per_fork=16\toutputs_distinct=true\tall_terms_closed=true\tleft_fork_address={left_address}\tright_fork_address={right_address}",
        leaves(&state),
        leaves(&left_output),
        leaves(&right_output),
        spine_arity(&state),
        spine_arity(&left_output),
        spine_arity(&right_output),
        leaves(&state) % 2 == 1,
        leaves(&left_output) % 2 == 1,
        leaves(&right_output) % 2 == 1,
    );
    retained_zero_history_all_redex_scan(&state, &left_output, &right_output);
}

fn retained_zero_history_all_redex_scan(state: &Expr, left_target: &Expr, right_target: &Expr) {
    fn is_closed(term: &Expr) -> bool {
        match term {
            Expr::S => true,
            Expr::Var(_) => false,
            Expr::App(left, right) => is_closed(left) && is_closed(right),
        }
    }

    const HORIZON: usize = 32;
    const LEAF_CAP: usize = 250_000;
    fn two_state_tree_observer(term: &Expr, s_state: bool, app_table: u8) -> bool {
        match term {
            Expr::S => s_state,
            Expr::Var(_) => panic!("closed two-state observer input"),
            Expr::App(left, right) => {
                let left_state = two_state_tree_observer(left, s_state, app_table);
                let right_state = two_state_tree_observer(right, s_state, app_table);
                let row = (usize::from(left_state) << 1) | usize::from(right_state);
                ((app_table >> row) & 1) != 0
            }
        }
    }
    let separators: Vec<_> = (0u8..32)
        .filter_map(|code| {
            let s_state = (code & 0b1_0000) != 0;
            let app_table = code & 0b0_1111;
            let left_state = two_state_tree_observer(left_target, s_state, app_table);
            let right_state = two_state_tree_observer(right_target, s_state, app_table);
            (left_state != right_state).then_some((code, s_state, app_table, left_state))
        })
        .collect();
    let mut left_nodes = Vec::new();
    let left_root = observer_postorder(left_target, &mut left_nodes);
    let mut right_nodes = Vec::new();
    let right_root = observer_postorder(right_target, &mut right_nodes);
    let mut observer_states = Vec::new();
    let mut three_state_separators = Vec::new();
    for s_state in 0u8..3 {
        for mut table_code in 0u32..3u32.pow(9) {
            let mut table = [0u8; 9];
            for value in &mut table {
                *value = (table_code % 3) as u8;
                table_code /= 3;
            }
            let left_state = observer_eval_postorder(
                &left_nodes,
                left_root,
                s_state,
                &table,
                &mut observer_states,
            );
            let right_state = observer_eval_postorder(
                &right_nodes,
                right_root,
                s_state,
                &table,
                &mut observer_states,
            );
            if left_state != right_state {
                three_state_separators.push((s_state, table, left_state, right_state));
            }
        }
    }
    let baseline_address = lo_step_with_address(state).map(|(_, address)| address);
    let baseline_after_first = lo_step(state).expect("baseline has an LO step");
    let baseline_after_first_address =
        lo_step_with_address(&baseline_after_first).map(|(_, address)| address);
    let mut addresses = Vec::new();
    collect_redex_addresses(state, "", &mut addresses);
    let mut training_pairs = Vec::with_capacity(addresses.len());
    for address in &addresses {
        let redex = at_address(state, address);
        let contractum = root_contract(redex).expect("enumerated training redex");
        let fork = replace_at_address(state, address, contractum);
        let resumed = lo_step(&fork).expect("each training fork has a resumed LO step");
        let mut fork_nodes = Vec::new();
        let fork_root = observer_postorder(&fork, &mut fork_nodes);
        let mut resumed_nodes = Vec::new();
        let resumed_root = observer_postorder(&resumed, &mut resumed_nodes);
        training_pairs.push((fork_nodes, fork_root, resumed_nodes, resumed_root));
    }
    let mut best_three_state: Option<((u8, [u8; 9], u8, u8), usize)> = None;
    let mut observer_states = Vec::new();
    for candidate_observer in &three_state_separators {
        let (s_state, table, accepting_state, _) = *candidate_observer;
        let mut accepting_paths = 0usize;
        for (fork_nodes, fork_root, resumed_nodes, resumed_root) in &training_pairs {
            let fork_state = observer_eval_postorder(
                fork_nodes,
                *fork_root,
                s_state,
                &table,
                &mut observer_states,
            );
            let resumed_state = observer_eval_postorder(
                resumed_nodes,
                *resumed_root,
                s_state,
                &table,
                &mut observer_states,
            );
            if fork_state == accepting_state || resumed_state == accepting_state {
                accepting_paths += 1;
            }
        }
        if best_three_state.is_none_or(|(_, best_count)| accepting_paths < best_count) {
            best_three_state = Some((*candidate_observer, accepting_paths));
        }
    }
    let first_three_state_separator = three_state_separators.first().copied();
    let (three_state_witness, minimum_early_accepting_paths) =
        best_three_state.expect("finite observer synthesis has a separator");
    let mut observer_trace_hits = vec![0usize; separators.len()];
    let mut three_state_accepting_traces = 0usize;
    let mut three_state_first_accepts = Vec::new();
    let mut completed = 0usize;
    let mut normal_stops = 0usize;
    let mut leaf_cap_stops = 0usize;
    let mut first_address_mismatches = 0usize;
    let mut first_address_mismatch = None;
    let mut left_target_hits = Vec::new();
    let mut right_target_hits = Vec::new();
    let mut max_leaves = leaves(state);
    let mut leaf_odd_at_fork = 0usize;
    let mut leaf_odd_seen = 0usize;
    let mut spine_odd_at_fork = 0usize;
    let mut spine_odd_seen = 0usize;
    let mut leaf_odd_first_times = vec![0usize; HORIZON + 1];
    let mut spine_odd_first_times = vec![0usize; HORIZON + 1];
    let mut leaf_odd_never = 0usize;
    let mut spine_odd_never = 0usize;

    for address in &addresses {
        let redex = at_address(state, address);
        let contractum = root_contract(redex).expect("enumerated redex");
        let mut candidate = replace_at_address(state, address, contractum);
        assert!(is_closed(&candidate), "closed contextual fork at {address}");
        let initial_leaves = leaves(&candidate);
        max_leaves = max_leaves.max(initial_leaves);
        assert!(
            initial_leaves <= LEAF_CAP,
            "closed fork leaf cap at {address}"
        );

        let mut first_leaf_odd = (initial_leaves % 2 == 1).then_some(0usize);
        let mut first_spine_odd = (spine_arity(&candidate) % 2 == 1).then_some(0usize);
        let mut left_target_seen = false;
        let mut right_target_seen = false;
        if &candidate == left_target {
            left_target_hits.push((address.clone(), 0usize));
            left_target_seen = true;
        }
        if &candidate == right_target {
            right_target_hits.push((address.clone(), 0usize));
            right_target_seen = true;
        }
        if first_leaf_odd == Some(0) {
            leaf_odd_at_fork += 1;
        }
        if first_spine_odd == Some(0) {
            spine_odd_at_fork += 1;
        }
        let mut observer_seen = vec![false; separators.len()];
        for (index, (_, s_state, app_table, accepting_state)) in separators.iter().enumerate() {
            observer_seen[index] =
                two_state_tree_observer(&candidate, *s_state, *app_table) == *accepting_state;
        }
        let (three_s_state, three_table, three_accepting_state, _) = three_state_witness;
        let mut three_state_first_accept =
            (observer_eval_expr(&candidate, three_s_state, &three_table) == three_accepting_state)
                .then_some(0usize);

        let mut resumed_steps = 0usize;
        let mut stopped = false;
        for step in 1..=HORIZON {
            let Some((next, selected_address)) = lo_step_with_address(&candidate) else {
                normal_stops += 1;
                stopped = true;
                break;
            };
            let expected_address = if Some(address.as_str()) == baseline_address.as_deref() {
                baseline_after_first_address.as_deref()
            } else {
                baseline_address.as_deref()
            };
            if step == 1 && Some(selected_address.as_str()) != expected_address {
                first_address_mismatches += 1;
                first_address_mismatch = Some((
                    address.clone(),
                    expected_address.map(str::to_string),
                    selected_address,
                ));
            }
            candidate = next;
            resumed_steps += 1;
            for (index, (_, s_state, app_table, accepting_state)) in separators.iter().enumerate() {
                if two_state_tree_observer(&candidate, *s_state, *app_table) == *accepting_state {
                    observer_seen[index] = true;
                }
            }
            if three_state_first_accept.is_none()
                && observer_eval_expr(&candidate, three_s_state, &three_table)
                    == three_accepting_state
            {
                three_state_first_accept = Some(resumed_steps);
            }
            if !left_target_seen && &candidate == left_target {
                left_target_hits.push((address.clone(), resumed_steps));
                left_target_seen = true;
            }
            if !right_target_seen && &candidate == right_target {
                right_target_hits.push((address.clone(), resumed_steps));
                right_target_seen = true;
            }
            let size = leaves(&candidate);
            max_leaves = max_leaves.max(size);
            if size > LEAF_CAP {
                leaf_cap_stops += 1;
                stopped = true;
                break;
            }
            assert!(is_closed(&candidate), "closed LO continuation at {address}");
            if first_leaf_odd.is_none() && size % 2 == 1 {
                first_leaf_odd = Some(step);
            }
            if first_spine_odd.is_none() && spine_arity(&candidate) % 2 == 1 {
                first_spine_odd = Some(step);
            }
        }
        if !stopped && resumed_steps == HORIZON {
            completed += 1;
        }
        if first_leaf_odd.is_some() {
            leaf_odd_seen += 1;
            leaf_odd_first_times[first_leaf_odd.unwrap()] += 1;
        } else {
            leaf_odd_never += 1;
        }
        if first_spine_odd.is_some() {
            spine_odd_seen += 1;
            spine_odd_first_times[first_spine_odd.unwrap()] += 1;
        } else {
            spine_odd_never += 1;
        }
        for (index, seen) in observer_seen.into_iter().enumerate() {
            if seen {
                observer_trace_hits[index] += 1;
            }
        }
        if let Some(first_accept) = three_state_first_accept {
            three_state_accepting_traces += 1;
            three_state_first_accepts.push((address.clone(), first_accept));
        }
    }
    println!(
        "retained_zero_history_all_redex_scan\tclosed=true\tredexes={}\tcompleted_32_lo={completed}\tnormal_stops={normal_stops}\tleaf_cap_stops={leaf_cap_stops}\tfirst_lo_address_mismatches={first_address_mismatches}\tfirst_lo_address_mismatch={first_address_mismatch:?}\tleft_target_hits={left_target_hits:?}\tright_target_hits={right_target_hits:?}\tleaf_odd_at_fork={leaf_odd_at_fork}\tleaf_odd_seen_within_horizon={leaf_odd_seen}\tleaf_odd_never={leaf_odd_never}\tleaf_odd_first_times={leaf_odd_first_times:?}\troot_spine_odd_at_fork={spine_odd_at_fork}\troot_spine_odd_seen_within_horizon={spine_odd_seen}\troot_spine_odd_never={spine_odd_never}\troot_spine_odd_first_times={spine_odd_first_times:?}\tmax_leaves={max_leaves}\tleaf_cap={LEAF_CAP}\tbaseline_first_address={baseline_address:?}",
        addresses.len(),
    );
    println!(
        "retained_zero_history_two_state_observers\tclass_size=32\tseparators={separators:?}\taccepting_trace_counts={observer_trace_hits:?}"
    );
    println!(
        "retained_zero_history_three_state_observers\tclass_size={}\tseparator_count={}\tfirst_separator={first_three_state_separator:?}\tminimum_early_accepting_paths={minimum_early_accepting_paths}\tselected_separator={three_state_witness:?}\taccepting_traces_within_32_lo={three_state_accepting_traces}\tfirst_accepts={three_state_first_accepts:?}",
        3usize.pow(10),
        three_state_separators.len(),
    );
}

fn archive_payload(k: usize, frame_level: usize, seed: Expr) -> Expr {
    app(
        app(tower(k), app(Expr::S, archive_frame(frame_level))),
        seed,
    )
}

fn expected_zero(x: Expr) -> Expr {
    let step = app(Expr::S, x);
    let seed = app(tower(1), step.clone());
    let tail = apply(step.clone(), [app(b(), step.clone()), seed.clone()]);
    app(app(seed.clone(), tail.clone()), app(app(step, seed), tail))
}

fn expected_zero_callback(x: Expr) -> Expr {
    let step = app(Expr::S, x.clone());
    let seed = app(tower(1), step.clone());
    let tail = apply(step.clone(), [app(b(), step.clone()), seed.clone()]);
    let copied_tail = apply(step, [seed, tail.clone()]);
    let predecessor = apply(tower(0), [app(Expr::S, x.clone()), tail.clone()]);
    app(
        app(app(x, predecessor.clone()), app(tail, predecessor)),
        copied_tail,
    )
}

fn expected_positive(k: usize, x: Expr) -> Expr {
    let step = app(Expr::S, x.clone());
    let seed = app(tower(k + 2), step.clone());
    let predecessor = apply(tower(k), [step, seed.clone()]);
    app(app(x, predecessor.clone()), app(seed, predecessor))
}

fn b06_three_state_dispatch_transfer_probe() {
    let passive_suffix = archive_frame(0);
    let contexts = [
        ("S", Expr::S),
        ("B", b()),
        ("F0", archive_frame(0)),
        ("F1", archive_frame(1)),
    ];
    for (name, continuation) in contexts {
        let zero = expected_zero_callback(continuation.clone());
        println!(
            "three_state_dispatch_transfer\tcontinuation={name}\tbranch=zero\tstate={}	state_with_F0_suffix={}	leaves={}",
            observer_eval_expr(&zero, 0, &B06_THREE_STATE_SELECTED_TABLE),
            observer_eval_expr(
                &app(zero.clone(), passive_suffix.clone()),
                0,
                &B06_THREE_STATE_SELECTED_TABLE
            ),
            leaves(&zero),
        );
        for k in 0..=8 {
            let positive = expected_positive(k, continuation.clone());
            println!(
                "three_state_dispatch_transfer\tcontinuation={name}\tbranch=positive_{k}\tstate={}	state_with_F0_suffix={}	leaves={}",
                observer_eval_expr(&positive, 0, &B06_THREE_STATE_SELECTED_TABLE),
                observer_eval_expr(
                    &app(positive.clone(), passive_suffix.clone()),
                    0,
                    &B06_THREE_STATE_SELECTED_TABLE
                ),
                leaves(&positive),
            );
        }
    }
}

fn b06_three_state_dispatch_synthesis_probe() {
    let passive_suffix = archive_frame(0);
    let mut zero_samples = Vec::new();
    let mut positive_samples = Vec::new();
    for frame_level in 0..=3 {
        let continuation = archive_frame(frame_level);
        let zero = expected_zero_callback(continuation.clone());
        let mut nodes = Vec::new();
        let root = observer_postorder(&zero, &mut nodes);
        zero_samples.push((nodes, root));
        let zero_with_suffix = app(zero, passive_suffix.clone());
        let mut nodes = Vec::new();
        let root = observer_postorder(&zero_with_suffix, &mut nodes);
        zero_samples.push((nodes, root));
        for k in 0..=8 {
            let positive = expected_positive(k, continuation.clone());
            let mut nodes = Vec::new();
            let root = observer_postorder(&positive, &mut nodes);
            positive_samples.push((nodes, root));
            let positive_with_suffix = app(positive, passive_suffix.clone());
            let mut nodes = Vec::new();
            let root = observer_postorder(&positive_with_suffix, &mut nodes);
            positive_samples.push((nodes, root));
        }
    }

    let mut states = Vec::new();
    let mut zero_consistent_tables = 0usize;
    let mut perfect_tables = Vec::new();
    for s_state in 0u8..3 {
        for mut table_code in 0u32..3u32.pow(9) {
            let mut table = [0u8; 9];
            for value in &mut table {
                *value = (table_code % 3) as u8;
                table_code /= 3;
            }
            let zero_state = observer_eval_postorder(
                &zero_samples[0].0,
                zero_samples[0].1,
                s_state,
                &table,
                &mut states,
            );
            let zeros_agree = zero_samples.iter().skip(1).all(|(nodes, root)| {
                observer_eval_postorder(nodes, *root, s_state, &table, &mut states) == zero_state
            });
            if !zeros_agree {
                continue;
            }
            zero_consistent_tables += 1;
            let positive_collision = positive_samples.iter().any(|(nodes, root)| {
                observer_eval_postorder(nodes, *root, s_state, &table, &mut states) == zero_state
            });
            if !positive_collision {
                perfect_tables.push((s_state, table, zero_state));
            }
        }
    }
    println!(
        "three_state_dispatch_synthesis\tclass_size={}\tzero_consistent_tables={zero_consistent_tables}\tperfect_zero_nonzero_decoders={}\tfirst={:?}\tcontinuations=F0..F3\tpositive_levels=0..8\tpassive_suffix=F0",
        3usize.pow(10),
        perfect_tables.len(),
        perfect_tables.first(),
    );
}

fn b06_synthesized_dispatch_transfer_probe() {
    let mut contexts = vec![("S".to_string(), Expr::S), ("B".to_string(), b())];
    for level in 0..=8 {
        contexts.push((format!("F{level}"), archive_frame(level)));
    }
    let suffixes = [
        ("bare", None),
        ("F0", Some(archive_frame(0))),
        ("F1", Some(archive_frame(1))),
    ];
    for (name, continuation) in contexts {
        let zero = expected_zero_callback(continuation.clone());
        for (suffix_name, suffix) in &suffixes {
            let zero_term = match suffix {
                Some(suffix) => app(zero.clone(), suffix.clone()),
                None => zero.clone(),
            };
            let zero_state = observer_eval_expr(&zero_term, 0, &B06_THREE_STATE_DISPATCH_TABLE);
            let mut positive_collisions = Vec::new();
            let mut positive_states = [0usize; 3];
            for k in 0..=32 {
                let positive = expected_positive(k, continuation.clone());
                let positive_term = match suffix {
                    Some(suffix) => app(positive, suffix.clone()),
                    None => positive,
                };
                let state = observer_eval_expr(&positive_term, 0, &B06_THREE_STATE_DISPATCH_TABLE);
                positive_states[usize::from(state)] += 1;
                if state == zero_state {
                    positive_collisions.push(k);
                }
            }
            println!(
                "synthesized_three_state_dispatch_transfer\tcontinuation={name}\tsuffix={suffix_name}\tzero_state={zero_state}\tpositive_state_counts={positive_states:?}\tpositive_collision_levels={positive_collisions:?}"
            );
        }
    }
}

fn b06_dispatch_growth_probe() {
    for frame_level in 0..=64 {
        let continuation = archive_frame(frame_level);
        let zero = expected_zero_callback(continuation.clone());
        for (suffix_name, suffix) in [
            ("bare", None),
            ("F0", Some(archive_frame(0))),
            ("F1", Some(archive_frame(1))),
        ] {
            let zero_term = match &suffix {
                Some(suffix) => app(zero.clone(), suffix.clone()),
                None => zero.clone(),
            };
            let zero_state = observer_eval_expr(&zero_term, 0, &B06_THREE_STATE_DISPATCH_TABLE);
            let mut positive_states = [0usize; 3];
            let mut collisions = Vec::new();
            for k in 0..=128 {
                let positive = expected_positive(k, continuation.clone());
                let positive_term = match &suffix {
                    Some(suffix) => app(positive, suffix.clone()),
                    None => positive,
                };
                let state = observer_eval_expr(&positive_term, 0, &B06_THREE_STATE_DISPATCH_TABLE);
                positive_states[usize::from(state)] += 1;
                if state == zero_state {
                    collisions.push(k);
                }
            }
            println!(
                "dispatch_frame_growth\tframe_level={frame_level}\tsuffix={suffix_name}\tzero_state={zero_state}\tpositive_state_counts={positive_states:?}\tpositive_collisions={collisions:?}"
            );
        }
    }
}

fn b06_dispatch_resumed_transition_probe() {
    let continuation = archive_frame(0);
    let suffix = archive_frame(0);
    let branches = [
        ("zero", expected_zero_callback(continuation.clone())),
        ("positive_0", expected_positive(0, continuation)),
    ];
    for (branch, residual) in branches {
        let mut current = app(residual, suffix.clone());
        println!(
            "dispatch_resumed_transition\tbranch={branch}\tstep=0\tstate={}\tleaves={}",
            observer_eval_expr(&current, 0, &B06_THREE_STATE_DISPATCH_TABLE),
            leaves(&current),
        );
        for step in 1..=32 {
            let Some(next) = lo_step(&current) else {
                println!("dispatch_resumed_transition\tbranch={branch}\tstopped_at={step}");
                break;
            };
            current = next;
            println!(
                "dispatch_resumed_transition\tbranch={branch}\tstep={step}\tstate={}\tleaves={}",
                observer_eval_expr(&current, 0, &B06_THREE_STATE_DISPATCH_TABLE),
                leaves(&current),
            );
        }
    }
}

fn b06_stable_first_step_observer_synthesis_probe() {
    let continuation = archive_frame(0);
    let suffix = archive_frame(0);
    let zero_start = app(expected_zero_callback(continuation.clone()), suffix.clone());
    let positive_start = app(expected_positive(0, continuation), suffix);
    let zero_next = lo_step(&zero_start).expect("zero LO successor");
    let positive_next = lo_step(&positive_start).expect("positive LO successor");
    let samples = [&zero_start, &zero_next, &positive_start, &positive_next].map(|term| {
        let mut nodes = Vec::new();
        let root = observer_postorder(term, &mut nodes);
        (nodes, root)
    });

    let mut states = Vec::new();
    let mut stable_separators = Vec::new();
    let mut zero_stable_tables = 0usize;
    let mut positive_stable_tables = 0usize;
    for s_state in 0u8..3 {
        for mut table_code in 0u32..3u32.pow(9) {
            let mut table = [0u8; 9];
            for value in &mut table {
                *value = (table_code % 3) as u8;
                table_code /= 3;
            }
            let values: [u8; 4] = std::array::from_fn(|index| {
                observer_eval_postorder(
                    &samples[index].0,
                    samples[index].1,
                    s_state,
                    &table,
                    &mut states,
                )
            });
            let zero_stable = values[0] == values[1];
            let positive_stable = values[2] == values[3];
            zero_stable_tables += usize::from(zero_stable);
            positive_stable_tables += usize::from(positive_stable);
            if zero_stable && positive_stable && values[0] != values[2] {
                stable_separators.push((s_state, table, values));
            }
        }
    }
    println!(
        "stable_first_step_observer_synthesis\tclass_size={}	zero_stable_tables={zero_stable_tables}	positive_stable_tables={positive_stable_tables}	stable_separators={}	first={:?}	continuation=F0	suffix=F0",
        3usize.pow(10),
        stable_separators.len(),
        stable_separators.first(),
    );
}

fn b06_stable_candidate_trace_probe() {
    let mut contexts = vec![("S".to_string(), Expr::S), ("B".to_string(), b())];
    for level in 0..=8 {
        contexts.push((format!("F{level}"), archive_frame(level)));
    }
    let suffixes = [
        ("bare", vec![]),
        ("F0", vec![archive_frame(0)]),
        ("F1", vec![archive_frame(1)]),
        ("S", vec![Expr::S]),
        ("F0_F1", vec![archive_frame(0), archive_frame(1)]),
        // A = S (S S) (S S) has observer state 1 and collapses the
        // boundary distinction between zero-state 2 and positive-state 0.
        ("A", vec![apply(Expr::S, [b(), b()])]),
    ];
    let mut stable_separating_traces = 0usize;
    let mut total_traces = 0usize;
    for (context_name, continuation) in contexts {
        for (suffix_name, suffix) in &suffixes {
            let zero = expected_zero_callback(continuation.clone());
            let zero = suffix.iter().cloned().fold(zero, app);
            let mut zero_states = vec![observer_eval_expr(
                &zero,
                0,
                &B06_THREE_STATE_STABLE_DISPATCH_TABLE,
            )];
            let mut zero_term = zero;
            for _ in 0..32 {
                let Some(next) = lo_step(&zero_term) else {
                    break;
                };
                zero_term = next;
                zero_states.push(observer_eval_expr(
                    &zero_term,
                    0,
                    &B06_THREE_STATE_STABLE_DISPATCH_TABLE,
                ));
            }
            for k in 0..=4 {
                let positive = expected_positive(k, continuation.clone());
                let positive = suffix.iter().cloned().fold(positive, app);
                let mut positive_states = vec![observer_eval_expr(
                    &positive,
                    0,
                    &B06_THREE_STATE_STABLE_DISPATCH_TABLE,
                )];
                let mut positive_term = positive;
                for _ in 0..32 {
                    let Some(next) = lo_step(&positive_term) else {
                        break;
                    };
                    positive_term = next;
                    positive_states.push(observer_eval_expr(
                        &positive_term,
                        0,
                        &B06_THREE_STATE_STABLE_DISPATCH_TABLE,
                    ));
                }
                let common = zero_states.len().min(positive_states.len());
                let equal_at_each_time = (0..common)
                    .filter(|&i| zero_states[i] != positive_states[i])
                    .count();
                let zero_stable = zero_states.iter().all(|&state| state == zero_states[0]);
                let positive_stable = positive_states
                    .iter()
                    .all(|&state| state == positive_states[0]);
                let separated = zero_states[0] != positive_states[0]
                    && (0..common).all(|i| zero_states[i] != positive_states[i]);
                total_traces += 1;
                stable_separating_traces +=
                    usize::from(zero_stable && positive_stable && separated && common == 33);
                println!(
                    "stable_candidate_trace\tcontinuation={context_name}\tsuffix={suffix_name}\tpositive_level={k}\tzero_start={}\tpositive_start={}\tzero_stable={zero_stable}\tpositive_stable={positive_stable}\tseparated_times={equal_at_each_time}/{common}",
                    zero_states[0], positive_states[0],
                );
            }
        }
    }
    println!(
        "stable_candidate_trace_summary\tstable_separating_traces={stable_separating_traces}/{total_traces}\tcontexts=S,B,F0..F8\tsuffixes=bare,F0,F1,S,F0_F1\tpositive_levels=0..4\tsteps=32"
    );
}

fn b06_dispatch_candidate_positive_growth_probe() {
    let continuation = archive_frame(0);
    let suffixes = [
        ("bare", vec![]),
        ("F0", vec![archive_frame(0)]),
        ("F1", vec![archive_frame(1)]),
        ("S", vec![Expr::S]),
        ("F0_F1", vec![archive_frame(0), archive_frame(1)]),
        ("A", vec![apply(Expr::S, [b(), b()])]),
        ("S_S", vec![Expr::S, Expr::S]),
    ];
    let mut redex_triples = BTreeMap::<[u8; 3], usize>::new();
    let mut local_observer_identity_failures = 0usize;
    for (suffix_name, suffix) in suffixes {
        let mut successful = 0usize;
        let mut failures = Vec::new();
        let mut positive_start_state_counts = [0usize; 3];
        let mut zero_start_state = None;
        for k in 0..=128 {
            let zero = suffix
                .iter()
                .cloned()
                .fold(expected_zero_callback(continuation.clone()), app);
            let positive = suffix
                .iter()
                .cloned()
                .fold(expected_positive(k, continuation.clone()), app);
            let mut zero_states = vec![observer_eval_expr(
                &zero,
                0,
                &B06_THREE_STATE_STABLE_DISPATCH_TABLE,
            )];
            let mut positive_states = vec![observer_eval_expr(
                &positive,
                0,
                &B06_THREE_STATE_STABLE_DISPATCH_TABLE,
            )];
            positive_start_state_counts[usize::from(positive_states[0])] += 1;
            let current_zero_state = zero_states[0];
            if zero_start_state.is_some_and(|state| state != current_zero_state) {
                failures.push(k);
            }
            zero_start_state = Some(current_zero_state);
            let mut zero_term = zero;
            let mut positive_term = positive;
            for _ in 0..32 {
                let (Some((z_next, z_address)), Some((p_next, p_address))) = (
                    lo_step_with_address(&zero_term),
                    lo_step_with_address(&positive_term),
                ) else {
                    break;
                };
                for (term, address) in [(&zero_term, z_address), (&positive_term, p_address)] {
                    let (x, y, z) = redex_arguments_at(term, &address)
                        .expect("the LO address points to an S redex");
                    let states = [x, y, z].map(|arg| {
                        observer_eval_expr(arg, 0, &B06_THREE_STATE_STABLE_DISPATCH_TABLE)
                    });
                    *redex_triples.entry(states).or_default() += 1;
                    let table = &B06_THREE_STATE_STABLE_DISPATCH_TABLE;
                    let app_state =
                        |left: u8, right: u8| table[usize::from(left) * 3 + usize::from(right)];
                    let before =
                        app_state(app_state(app_state(0, states[0]), states[1]), states[2]);
                    let after = app_state(
                        app_state(states[0], states[2]),
                        app_state(states[1], states[2]),
                    );
                    local_observer_identity_failures += usize::from(before != after);
                }
                zero_term = z_next;
                positive_term = p_next;
                zero_states.push(observer_eval_expr(
                    &zero_term,
                    0,
                    &B06_THREE_STATE_STABLE_DISPATCH_TABLE,
                ));
                positive_states.push(observer_eval_expr(
                    &positive_term,
                    0,
                    &B06_THREE_STATE_STABLE_DISPATCH_TABLE,
                ));
            }
            let valid = zero_states.len() == 33
                && positive_states.len() == 33
                && zero_states.iter().all(|&state| state == zero_states[0])
                && positive_states
                    .iter()
                    .all(|&state| state == positive_states[0])
                && zero_states[0] != positive_states[0];
            if valid {
                successful += 1;
            } else {
                failures.push(k);
            }
        }
        println!(
            "dispatch_candidate_positive_growth\tsuffix={suffix_name}\tzero_start_state={zero_start_state:?}\tpositive_start_state_counts={positive_start_state_counts:?}\tstable_separating_levels={successful}/129\tfailure_levels={failures:?}\tframe=F0\tsteps=32"
        );
    }
    println!(
        "dispatch_candidate_redex_state_analysis\tunique_argument_state_triples={}\tlocal_observer_identity_failures={local_observer_identity_failures}\ttriple_counts={redex_triples:?}",
        redex_triples.len(),
    );
}

fn b06_full_trace_stable_observer_synthesis_probe() {
    let continuation = archive_frame(0);
    let suffix = archive_frame(0);
    let mut branches = [
        app(expected_zero_callback(continuation.clone()), suffix.clone()),
        app(expected_positive(0, continuation), suffix),
    ];
    let mut snapshots: [Vec<Vec<ObserverNode>>; 2] = std::array::from_fn(|_| Vec::new());
    let mut roots: [Vec<usize>; 2] = std::array::from_fn(|_| Vec::new());
    for step in 0..=32 {
        for branch in 0..2 {
            let mut nodes = Vec::new();
            let root = observer_postorder(&branches[branch], &mut nodes);
            snapshots[branch].push(nodes);
            roots[branch].push(root);
        }
        if step < 32 {
            for branch in 0..2 {
                branches[branch] = lo_step(&branches[branch])
                    .expect("both selected LO traces continue through 32 steps");
            }
        }
    }

    let mut states = Vec::new();
    let mut zero_stable_tables = 0usize;
    let mut positive_stable_tables = 0usize;
    let mut full_stable_separators = Vec::new();
    for s_state in 0u8..3 {
        for mut table_code in 0u32..3u32.pow(9) {
            let mut table = [0u8; 9];
            for value in &mut table {
                *value = (table_code % 3) as u8;
                table_code /= 3;
            }
            let zero_state = observer_eval_postorder(
                &snapshots[0][0],
                roots[0][0],
                s_state,
                &table,
                &mut states,
            );
            let zero_stable = (1..snapshots[0].len()).all(|index| {
                observer_eval_postorder(
                    &snapshots[0][index],
                    roots[0][index],
                    s_state,
                    &table,
                    &mut states,
                ) == zero_state
            });
            let positive_state = observer_eval_postorder(
                &snapshots[1][0],
                roots[1][0],
                s_state,
                &table,
                &mut states,
            );
            let positive_stable = (1..snapshots[1].len()).all(|index| {
                observer_eval_postorder(
                    &snapshots[1][index],
                    roots[1][index],
                    s_state,
                    &table,
                    &mut states,
                ) == positive_state
            });
            zero_stable_tables += usize::from(zero_stable);
            positive_stable_tables += usize::from(positive_stable);
            if zero_stable && positive_stable && zero_state != positive_state {
                full_stable_separators.push((s_state, table, zero_state, positive_state));
            }
        }
    }
    println!(
        "full_trace_stable_observer_synthesis\tclass_size={}	steps=32	zero_stable_tables={zero_stable_tables}	positive_stable_tables={positive_stable_tables}	full_stable_separators={}	first={:?}	continuation=F0	suffix=F0",
        3usize.pow(10),
        full_stable_separators.len(),
        full_stable_separators.first(),
    );
}

fn b06_cross_suffix_stable_observer_synthesis_probe() {
    let continuation = archive_frame(0);
    let suffixes = [
        ("bare", vec![]),
        ("F0", vec![archive_frame(0)]),
        ("F1", vec![archive_frame(1)]),
        ("S", vec![Expr::S]),
        ("F0_F1", vec![archive_frame(0), archive_frame(1)]),
        ("A", vec![apply(Expr::S, [b(), b()])]),
        ("S_S", vec![Expr::S, Expr::S]),
    ];
    let traces: Vec<Vec<Vec<(Vec<ObserverNode>, usize)>>> = suffixes
        .iter()
        .map(|(_, suffix)| {
            let mut initial_terms = vec![suffix
                .iter()
                .cloned()
                .fold(expected_zero_callback(continuation.clone()), app)];
            for level in 0..=4 {
                initial_terms.push(
                    suffix
                        .iter()
                        .cloned()
                        .fold(expected_positive(level, continuation.clone()), app),
                );
            }
            initial_terms
                .into_iter()
                .map(|mut term| {
                    let mut snapshots = Vec::new();
                    for step in 0..=32 {
                        let mut nodes = Vec::new();
                        let root = observer_postorder(&term, &mut nodes);
                        snapshots.push((nodes, root));
                        if step < 32 {
                            term =
                                lo_step(&term).expect("cross-suffix trace continues for 32 steps");
                        }
                    }
                    snapshots
                })
                .collect()
        })
        .collect();

    let mut states = Vec::new();
    let mut stable_tables = 0usize;
    let mut joint_separators = Vec::new();
    for s_state in 0u8..3 {
        for mut table_code in 0u32..3u32.pow(9) {
            let mut table = [0u8; 9];
            for value in &mut table {
                *value = (table_code % 3) as u8;
                table_code /= 3;
            }
            let mut stable = true;
            let mut separated = true;
            let mut endpoint_states = Vec::new();
            for suffix_traces in &traces {
                let endpoints: Vec<u8> = suffix_traces
                    .iter()
                    .map(|trace| {
                        let (nodes, root) = &trace[0];
                        observer_eval_postorder(nodes, *root, s_state, &table, &mut states)
                    })
                    .collect();
                let zero_state = endpoints[0];
                separated &= endpoints[1..].iter().all(|&state| state != zero_state);
                endpoint_states.push(endpoints);
                for trace in suffix_traces {
                    let (nodes, root) = &trace[0];
                    let initial =
                        observer_eval_postorder(nodes, *root, s_state, &table, &mut states);
                    stable &= trace[1..].iter().all(|(nodes, root)| {
                        observer_eval_postorder(nodes, *root, s_state, &table, &mut states)
                            == initial
                    });
                }
            }
            stable_tables += usize::from(stable);
            if stable && separated {
                joint_separators.push((s_state, table, endpoint_states));
            }
        }
    }
    println!(
        "cross_suffix_stable_observer_synthesis\tclass_size={}\tsteps=32\tpositive_levels=0..4\tsuffixes=bare,F0,F1,S,F0_F1,A,S_S\tstable_tables={stable_tables}\tjoint_separators={}\tfirst={:?}",
        3usize.pow(10),
        joint_separators.len(),
        joint_separators.first(),
    );
}

fn b06_injective_context_observer_synthesis_probe() {
    let continuation = archive_frame(0);
    let mut initial_terms = vec![expected_zero_callback(continuation.clone())];
    for level in 0..=4 {
        initial_terms.push(expected_positive(level, continuation.clone()));
    }
    let traces: Vec<Vec<(Vec<ObserverNode>, usize)>> = initial_terms
        .into_iter()
        .map(|mut term| {
            let mut snapshots = Vec::new();
            for step in 0..=32 {
                let mut nodes = Vec::new();
                let root = observer_postorder(&term, &mut nodes);
                snapshots.push((nodes, root));
                if step < 32 {
                    term = lo_step(&term).expect("core trace continues for 32 LO steps");
                }
            }
            snapshots
        })
        .collect();

    let mut states = Vec::new();
    let mut suffix_injective_tables = 0usize;
    let mut stable_tables = 0usize;
    let mut separators = Vec::new();
    for s_state in 0u8..3 {
        for mut table_code in 0u32..3u32.pow(9) {
            let mut table = [0u8; 9];
            for value in &mut table {
                *value = (table_code % 3) as u8;
                table_code /= 3;
            }
            // Closed suffix arguments are generated from the S state and
            // arbitrary hole state 0. Require every reachable right argument
            // to act injectively on all reachable left states.
            let mut reachable = [false; 3];
            reachable[usize::from(s_state)] = true;
            reachable[0] = true;
            loop {
                let previous = reachable;
                for left in 0..3 {
                    for right in 0..3 {
                        if previous[left] && previous[right] {
                            reachable[usize::from(table[left * 3 + right])] = true;
                        }
                    }
                }
                if reachable == previous {
                    break;
                }
            }
            let reachable_states: Vec<usize> = (0..3).filter(|&i| reachable[i]).collect();
            let suffix_injective = reachable_states.iter().all(|&right| {
                let mut image = [false; 3];
                reachable_states.iter().all(|&left| {
                    let output = usize::from(table[left * 3 + right]);
                    let unique = !image[output];
                    image[output] = true;
                    unique
                })
            });
            if !suffix_injective {
                continue;
            }
            suffix_injective_tables += 1;
            let initial_states: Vec<u8> = traces
                .iter()
                .map(|trace| {
                    let (nodes, root) = &trace[0];
                    observer_eval_postorder(nodes, *root, s_state, &table, &mut states)
                })
                .collect();
            let stable = traces.iter().enumerate().all(|(trace_index, trace)| {
                let initial = initial_states[trace_index];
                trace[1..].iter().all(|(nodes, root)| {
                    observer_eval_postorder(nodes, *root, s_state, &table, &mut states) == initial
                })
            });
            let separated = initial_states[1..]
                .iter()
                .all(|&state| state != initial_states[0]);
            stable_tables += usize::from(stable);
            if stable && separated {
                separators.push((s_state, table, initial_states));
            }
        }
    }
    println!(
        "injective_context_observer_synthesis\tfull_class={}\tsuffix_injective_tables={suffix_injective_tables}\tpositive_levels=0..4\tsteps=32\tstable_tables={stable_tables}\tstable_separators={}\tfirst={:?}",
        3usize.pow(10),
        separators.len(),
        separators.first(),
    );
}

fn b06_cross_suffix_candidate_growth_probe() {
    let continuation = archive_frame(0);
    let suffixes = [
        ("bare", vec![]),
        ("F0", vec![archive_frame(0)]),
        ("F1", vec![archive_frame(1)]),
        ("S", vec![Expr::S]),
        ("F0_F1", vec![archive_frame(0), archive_frame(1)]),
        ("A", vec![apply(Expr::S, [b(), b()])]),
        ("S_S", vec![Expr::S, Expr::S]),
    ];
    for (suffix_name, suffix) in suffixes {
        let trace_states = |mut term: Expr| {
            let mut values = Vec::new();
            for step in 0..=32 {
                values.push(observer_eval_expr(
                    &term,
                    0,
                    &B06_THREE_STATE_CONTEXT_STABLE_TABLE,
                ));
                if step < 32 {
                    term = lo_step(&term).expect("trace continues for 32 LO steps");
                }
            }
            values
        };
        let zero_states = trace_states(
            suffix
                .iter()
                .cloned()
                .fold(expected_zero_callback(continuation.clone()), app),
        );
        let mut stable_separating = 0usize;
        let mut stable_colliding = 0usize;
        let mut unstable = Vec::new();
        for k in 0..=128 {
            let positive_states = trace_states(
                suffix
                    .iter()
                    .cloned()
                    .fold(expected_positive(k, continuation.clone()), app),
            );
            let zero_stable = zero_states.iter().all(|&state| state == zero_states[0]);
            let positive_stable = positive_states
                .iter()
                .all(|&state| state == positive_states[0]);
            if zero_stable && positive_stable {
                if zero_states[0] == positive_states[0] {
                    stable_colliding += 1;
                } else {
                    stable_separating += 1;
                }
            } else {
                unstable.push(k);
            }
        }
        println!(
            "cross_suffix_candidate_growth\tsuffix={suffix_name}\tzero_states={zero_states:?}\tstable_separating={stable_separating}/129\tstable_colliding={stable_colliding}/129\tunstable_levels={unstable:?}\tsteps=32"
        );
    }
}

fn b06_full_trace_zero_positive_observer_synthesis_probe() {
    let continuation = archive_frame(0);
    let suffix = archive_frame(0);
    let mut branch_terms = vec![app(
        expected_zero_callback(continuation.clone()),
        suffix.clone(),
    )];
    for k in 0..=4 {
        branch_terms.push(app(
            expected_positive(k, continuation.clone()),
            suffix.clone(),
        ));
    }
    let mut snapshots: Vec<Vec<Vec<ObserverNode>>> =
        (0..branch_terms.len()).map(|_| Vec::new()).collect();
    let mut roots: Vec<Vec<usize>> = (0..branch_terms.len()).map(|_| Vec::new()).collect();
    for step in 0..=32 {
        for branch in 0..branch_terms.len() {
            let mut nodes = Vec::new();
            let root = observer_postorder(&branch_terms[branch], &mut nodes);
            snapshots[branch].push(nodes);
            roots[branch].push(root);
        }
        if step < 32 {
            for term in &mut branch_terms {
                *term = lo_step(term).expect("all selected traces continue through step 32");
            }
        }
    }

    let mut states = Vec::new();
    let mut first_step_decoders = 0usize;
    let mut full_trace_decoders = Vec::new();
    for s_state in 0u8..3 {
        for mut table_code in 0u32..3u32.pow(9) {
            let mut table = [0u8; 9];
            for value in &mut table {
                *value = (table_code % 3) as u8;
                table_code /= 3;
            }
            let zero_state = observer_eval_postorder(
                &snapshots[0][0],
                roots[0][0],
                s_state,
                &table,
                &mut states,
            );
            let zero_next = observer_eval_postorder(
                &snapshots[0][1],
                roots[0][1],
                s_state,
                &table,
                &mut states,
            );
            if zero_state != zero_next {
                continue;
            }
            let mut positive_state = None;
            let mut first_step_ok = true;
            for branch in 1..snapshots.len() {
                let initial = observer_eval_postorder(
                    &snapshots[branch][0],
                    roots[branch][0],
                    s_state,
                    &table,
                    &mut states,
                );
                let next = observer_eval_postorder(
                    &snapshots[branch][1],
                    roots[branch][1],
                    s_state,
                    &table,
                    &mut states,
                );
                if initial != next || initial == zero_state {
                    first_step_ok = false;
                    break;
                }
                if positive_state.is_some_and(|state| state != initial) {
                    first_step_ok = false;
                    break;
                }
                positive_state = Some(initial);
            }
            if !first_step_ok {
                continue;
            }
            first_step_decoders += 1;
            let zero_full = (2..snapshots[0].len()).all(|index| {
                observer_eval_postorder(
                    &snapshots[0][index],
                    roots[0][index],
                    s_state,
                    &table,
                    &mut states,
                ) == zero_state
            });
            if !zero_full {
                continue;
            }
            let positive_full = (1..snapshots.len()).all(|branch| {
                (2..snapshots[branch].len()).all(|index| {
                    observer_eval_postorder(
                        &snapshots[branch][index],
                        roots[branch][index],
                        s_state,
                        &table,
                        &mut states,
                    ) == positive_state.unwrap()
                })
            });
            if positive_full {
                full_trace_decoders.push((s_state, table, zero_state, positive_state.unwrap()));
            }
        }
    }
    println!(
        "full_trace_zero_positive_observer_synthesis\tclass_size={}	steps=32	positive_levels=0..4	first_step_decoders={first_step_decoders}	full_trace_decoders={}	first={:?}	continuation=F0	suffix=F0",
        3usize.pow(10),
        full_trace_decoders.len(),
        full_trace_decoders.first(),
    );
}

fn reduce_exactly(mut term: Expr, steps: usize) -> Expr {
    for _ in 0..steps {
        term = lo_step(&term).expect("expected LO contraction");
    }
    term
}

fn queue_dispatch_term(q: Expr, cell: Expr) -> Expr {
    let x = app(b(), q);
    let y = app(tower(1), x.clone());
    apply(app(app(Expr::S, Expr::S), x), [y, cell])
}

fn queue_dispatch_parameters(term: &Expr) -> Option<(Expr, Expr)> {
    let mut head = term;
    while let Expr::App(left, _) = head {
        head = left;
    }
    if *head != Expr::S {
        return None;
    }
    let args = spine_arguments(term);
    if args.len() < 4 || args[0] != &Expr::S {
        return None;
    }
    let x = args[1];
    let x_args = spine_arguments(x);
    let mut x_head = x;
    while let Expr::App(left, _) = x_head {
        x_head = left;
    }
    if *x_head != Expr::S || x_args.len() != 2 || x_args[0] != &Expr::S {
        return None;
    }
    let expected_y = app(tower(1), (*x).clone());
    if args[2] != &expected_y {
        return None;
    }
    Some((x_args[1].clone(), args[3].clone()))
}

/// Decompose `cell = T_k A Y` from its exact left-spine prefix, if possible.
fn archive_counter_cell_decomposition(cell: &Expr) -> Option<(usize, Expr, Expr)> {
    let arguments = spine_arguments(cell);
    if arguments.len() < 4 {
        return None;
    }
    (0..=256).find_map(|level| {
        let tower_term = tower(level);
        let prefix = spine_arguments(&tower_term);
        if prefix.len() + 2 == arguments.len()
            && prefix
                .iter()
                .zip(&arguments)
                .all(|(left, right)| left == right)
        {
            Some((
                level,
                (*arguments[prefix.len()]).clone(),
                (*arguments[prefix.len() + 1]).clone(),
            ))
        } else {
            None
        }
    })
}

fn b_iter(level: usize, base: Expr) -> Expr {
    (0..level).fold(base, |term, _| app(b(), term))
}

fn queue_cell_components(q: &Expr) -> (Expr, Expr, Expr) {
    let x = app(b(), q.clone());
    let a = app(b(), x.clone());
    let y = app(tower(1), x.clone());
    (x, a, y)
}

fn expected_queue_cell(q: &Expr) -> Expr {
    let (x, a, y) = queue_cell_components(q);
    apply(app(x, a), [y])
}

fn bounded_dispatch_closure_probe() {
    let alphabet = [
        ("S", Expr::S),
        ("B", b()),
        ("T0", tower(0)),
        ("T1", tower(1)),
    ];
    let mut cases = 0;
    let mut closed_cases = 0;
    for (q_name, q) in &alphabet {
        for (cell_name, cell) in &alphabet {
            cases += 1;
            let start = queue_dispatch_term(q.clone(), cell.clone());
            assert_eq!(
                queue_dispatch_parameters(&start),
                Some((q.clone(), cell.clone())),
                "dispatcher recognizer accepts its constructor",
            );
            assert_eq!(
                queue_dispatch_parameters(&app(start.clone(), Expr::Var(9))),
                Some((q.clone(), cell.clone())),
                "dispatcher recognizer accepts an arbitrary trailing argument",
            );
            let mut state = reduce_exactly(start, 6);
            let mut first_match = None;
            for step in 0..=64 {
                if let Some((next_q, next_cell)) = queue_dispatch_parameters(&state) {
                    first_match = Some((step, leaves(&next_q), leaves(&next_cell)));
                }
                if first_match.is_some() || step == 64 {
                    break;
                }
                let Some(next) = lo_step(&state) else {
                    break;
                };
                state = next;
            }
            if first_match.is_some() {
                closed_cases += 1;
            }
            println!(
                "queue_dispatch_closure_probe\tq={q_name}\tcell={cell_name}\tfirst_dispatch_form_after_prefix={first_match:?}\tfinal_spine={}\tfinal_leaves={}",
                spine_arity(&state),
                leaves(&state),
            );
        }
    }
    println!(
        "queue_dispatch_closure_summary\tcases={cases}\tdispatch_form_with_arbitrary_q_cell_and_suffix_within_64={closed_cases}\tstarting_q_alphabet=S,B,T0,T1\tstarting_cell_alphabet=S,B,T0,T1"
    );
}

fn derived_cell_generic_probe() {
    let mut payloads = vec![("variable".to_string(), Expr::Var(4))];
    payloads.extend((0..=8).map(|n| (format!("T{n}"), tower(n))));
    payloads.extend((0..=4).map(|n| (format!("frame{n}"), archive_frame(n))));
    for (name, payload) in payloads {
        let q = app(b(), payload);
        let x = app(b(), q.clone());
        let cell = apply(q.clone(), [app(b(), x.clone()), app(tower(1), x.clone())]);
        let mut state = queue_dispatch_term(q.clone(), cell);
        let mut seen_cells = Vec::new();
        let mut transitions_found = 0;
        for transition in 1..=12 {
            let mut reentry = None;
            for steps in 1..=64 {
                if leaves(&state) > 250_000 {
                    break;
                }
                let Some(next) = lo_step(&state) else {
                    break;
                };
                state = next;
                if let Some((next_q, next_cell)) = queue_dispatch_parameters(&state) {
                    reentry = Some((steps, next_q, next_cell));
                    break;
                }
            }
            let Some((steps, next_q, next_cell)) = reentry else {
                println!(
                    "queue_dispatch_derived_cell_transition\tpayload={name}\ttransition={transition}\treentry=None\tstate_leaves={}\tstate_spine={}",
                    leaves(&state),
                    spine_arity(&state),
                );
                break;
            };
            transitions_found += 1;
            let suffix_len = spine_arguments(&state).len().saturating_sub(4);
            let repeated = seen_cells.iter().position(|old| old == &next_cell);
            println!(
                "queue_dispatch_derived_cell_transition\tpayload={name}\ttransition={transition}\tlo_steps={steps}\tq_preserved={}\tcell_leaves={}\tsuffix_args={suffix_len}\trepeated_cell_at={repeated:?}\tcell={}",
                next_q == q,
                leaves(&next_cell),
                pretty_labeled(&next_cell, &[], 10),
            );
            if next_q != q || repeated.is_some() {
                break;
            }
            seen_cells.push(next_cell);
        }
        println!(
            "queue_dispatch_derived_cell_summary\tpayload={name}\ttransitions_found={transitions_found}"
        );
    }
}

fn tower_cell_decrement_probe() {
    let controls = [
        ("variable", Expr::Var(4)),
        ("S", Expr::S),
        ("B", b()),
        ("T0", tower(0)),
        ("T1", tower(1)),
        ("frame0", archive_frame(0)),
    ];
    let suffix = vec![tower(0), Expr::Var(7), b()];
    let mut cases = 0;
    for (name, q) in controls {
        let x = app(b(), q.clone());
        let y = app(tower(1), x.clone());
        let a = app(b(), x.clone());
        for k in 0..=8 {
            let old_cell = apply(tower(k + 1), [a.clone(), y.clone()]);
            let new_cell = apply(tower(k), [a.clone(), y.clone()]);
            let z = app(app(tower(0), x.clone()), old_cell.clone());
            let w = app(app(q.clone(), old_cell.clone()), z.clone());
            let v = apply(app(x.clone(), y.clone()), [old_cell.clone()]);
            let start = apply(queue_dispatch_term(q.clone(), old_cell), suffix.clone());
            let expected = apply(
                queue_dispatch_term(q.clone(), new_cell),
                [z, w, v].into_iter().chain(suffix.clone()),
            );
            assert_eq!(reduce_exactly(start, 8), expected, "q={name}, k={k}");
            cases += 1;
        }
    }
    println!(
        "queue_dispatch_tower_cell_decrement\tcases={cases}\tk_range=0..8\tq_controls=6\tsuffix_len={}",
        suffix.len(),
    );
}

fn tower_countdown_sequence_probe() {
    let mut transitions = 0;
    for n in 0..=8 {
        let payload = tower(n);
        let q = app(b(), payload);
        let x = app(b(), q.clone());
        let y = app(tower(1), x.clone());
        let a = app(b(), x.clone());
        let mut suffix = vec![Expr::Var(8), tower(0)];
        let mut state = apply(
            queue_dispatch_term(q.clone(), apply(tower(n + 1), [a.clone(), y.clone()])),
            suffix.clone(),
        );
        for k in (0..=n).rev() {
            let old_cell = apply(tower(k + 1), [a.clone(), y.clone()]);
            let new_cell = apply(tower(k), [a.clone(), y.clone()]);
            let z = app(app(tower(0), x.clone()), old_cell.clone());
            let w = app(app(q.clone(), old_cell.clone()), z.clone());
            let v = apply(app(x.clone(), y.clone()), [old_cell]);
            let mut next_suffix = vec![z, w, v];
            next_suffix.extend(suffix);
            let expected = apply(
                queue_dispatch_term(q.clone(), new_cell),
                next_suffix.clone(),
            );
            state = reduce_exactly(state, 8);
            assert_eq!(state, expected, "tower countdown n={n}, k={k}");
            suffix = next_suffix;
            transitions += 1;
        }
        assert_eq!(suffix.len(), 3 * (n + 1) + 2);
        let (final_q, final_cell) =
            queue_dispatch_parameters(&state).expect("countdown reaches the zero-cell dispatcher");
        assert_eq!(final_q, q);
        assert_eq!(final_cell, apply(tower(0), [a, y]));
        let zero_state = state.clone();
        let mut terminal_probe = state;
        let mut reentered = false;
        for _ in 0..64 {
            if leaves(&terminal_probe) > 250_000 {
                break;
            }
            let Some(next) = lo_step(&terminal_probe) else {
                break;
            };
            terminal_probe = next;
            if queue_dispatch_parameters(&terminal_probe).is_some() {
                reentered = true;
                break;
            }
        }
        assert!(!reentered, "zero cell re-enters dispatcher at level {n}");

        // Keep one small, reproducible residual trace for the unresolved C_0
        // readout question. This is exploratory evidence, not a transition
        // theorem beyond the already-proved countdown endpoint.
        if n == 0 {
            let zero_x = app(b(), q.clone());
            let zero_y = app(tower(1), zero_x.clone());
            let zero_a = app(b(), zero_x.clone());
            let zero_cell = apply(tower(0), [zero_a.clone(), zero_y.clone()]);
            let zero_z = app(app(tower(0), zero_x.clone()), zero_cell.clone());
            let zero_w = app(app(q.clone(), zero_cell.clone()), zero_z.clone());
            let zero_v = apply(app(zero_x.clone(), zero_y.clone()), [zero_cell.clone()]);
            let mut expanded_suffix = vec![
                zero_y.clone(),
                zero_z.clone(),
                zero_w.clone(),
                zero_v.clone(),
            ];
            expanded_suffix.extend(suffix.clone());
            let first_zero_residual = apply(
                app(app(b(), zero_a.clone()), app(b(), zero_a.clone())),
                expanded_suffix,
            );
            assert_eq!(
                reduce_exactly(zero_state.clone(), 7),
                first_zero_residual,
                "zero cell first post-dispatch residual"
            );
            let zero_e = apply(
                app(zero_a.clone(), app(b(), zero_a.clone())),
                [zero_y.clone()],
            );
            let zero_r = app(app(tower(0), zero_x.clone()), zero_e.clone());
            let zero_g = apply(app(zero_a.clone(), zero_y.clone()), [zero_e.clone()]);
            let mut handoff_suffix = vec![zero_g, zero_z.clone(), zero_w.clone(), zero_v.clone()];
            handoff_suffix.extend(suffix.clone());
            let control_handoff = apply(
                app(
                    app(zero_e.clone(), zero_r.clone()),
                    app(app(q.clone(), zero_e.clone()), zero_r),
                ),
                handoff_suffix,
            );
            assert_eq!(
                reduce_exactly(zero_state.clone(), 15),
                control_handoff,
                "zero cell control handoff residual"
            );
            let labels = [
                ("q", &q),
                ("X", &zero_x),
                ("Y", &zero_y),
                ("C0", &zero_cell),
            ];
            println!(
                "zero_readout_trace\tstep=0\tspine_arity={}\tleaves={}\tterm={}",
                spine_arity(&zero_state),
                leaves(&zero_state),
                pretty_labeled(&zero_state, &labels, 24),
            );
            let mut trace = zero_state;
            for step in 1..=16 {
                let (next, address) = lo_step_with_address(&trace)
                    .expect("zero endpoint remains reducible through the trace window");
                trace = next;
                println!(
                    "zero_readout_trace\tstep={step}\tredex={address}\tspine_arity={}\tleaves={}\tterm={}",
                    spine_arity(&trace),
                    leaves(&trace),
                    pretty_labeled(&trace, &labels, 24),
                );
            }
        }
    }
    println!(
        "queue_dispatch_tower_countdown_sequence\tlevels=0..8\ttransitions={transitions}\tsteps_per_transition=8\texternal_suffix_len=2\tall_exact_residuals=true\tzero_cell_reentry_steps=64\tleaf_cap=250000\tzero_reentries=0"
    );
}

fn zero_cell_control_handoff_probe() {
    let controls = [
        ("S", Expr::S),
        ("B", b()),
        ("B_T0", app(b(), tower(0))),
        ("B_T1", app(b(), tower(1))),
        ("variable", Expr::Var(9)),
        ("root_redex", apply(Expr::S, [Expr::S, Expr::S, Expr::S])),
    ];
    let suffix = vec![tower(0), Expr::Var(10)];
    for (name, q) in controls {
        let x = app(b(), q.clone());
        let y = app(tower(1), x.clone());
        let a = app(b(), x.clone());
        let zero_cell = apply(tower(0), [a.clone(), y.clone()]);
        let z = app(app(tower(0), x.clone()), zero_cell.clone());
        let w = app(app(q.clone(), zero_cell.clone()), z.clone());
        let v = apply(app(x.clone(), y.clone()), [zero_cell.clone()]);
        let e = apply(app(a.clone(), app(b(), a.clone())), [y.clone()]);
        let r = app(app(tower(0), x.clone()), e.clone());
        let g = apply(app(a, y.clone()), [e.clone()]);
        let q_call = apply(q.clone(), [e.clone(), r.clone()]);
        let mut expected_suffix = vec![g, z, w, v];
        expected_suffix.extend(suffix.clone());
        let expected = apply(
            app(app(e.clone(), r.clone()), q_call.clone()),
            expected_suffix.clone(),
        );
        let e_next = apply(
            app(Expr::S, app(b(), app(b(), x.clone()))),
            [app(x.clone(), app(b(), app(b(), x.clone()))), y.clone()],
        );
        let mut next_suffix = vec![q_call, expected_suffix[0].clone()];
        next_suffix.extend(expected_suffix[1..].iter().cloned());
        let expected_next = apply(app(e_next, r), next_suffix);
        let start = apply(queue_dispatch_term(q.clone(), zero_cell), suffix.clone());
        assert_eq!(
            reduce_exactly(start.clone(), 15),
            expected,
            "zero-cell control handoff q={name}"
        );
        assert_eq!(
            reduce_exactly(start, 16),
            expected_next,
            "zero-cell first post-handoff step q={name}"
        );
    }
    println!(
        "queue_zero_cell_control_handoff\tcontrols=6\tsteps=15+1\texact_residuals=true\tsuffix_len=2"
    );
}

fn zero_cell_post_handoff_probe() {
    let controls = [
        ("S", Expr::S),
        ("B", b()),
        ("B_T0", app(b(), tower(0))),
        ("B_T1", app(b(), tower(1))),
        ("variable", Expr::Var(9)),
        ("root_redex", apply(Expr::S, [Expr::S, Expr::S, Expr::S])),
        ("S_S", apply(Expr::S, [Expr::S])),
        ("S_B", apply(Expr::S, [b()])),
        ("S_T0", apply(Expr::S, [tower(0)])),
        ("S_T1", apply(Expr::S, [tower(1)])),
        ("S_v", apply(Expr::S, [Expr::Var(11)])),
        ("T0", tower(0)),
        ("T2", tower(2)),
        ("T3", tower(3)),
        ("S_S_B_S", apply(Expr::S, [Expr::S, b(), Expr::S])),
        ("S_B_S_B", apply(Expr::S, [b(), Expr::S, b()])),
        ("S_B_B_T1", apply(Expr::S, [b(), b(), tower(1)])),
        ("nested_B_T2", app(b(), app(b(), tower(2)))),
    ];
    let suffix = vec![tower(0), Expr::Var(10)];
    let mut all_addresses = Vec::new();
    let mut all_max_leaves = 0usize;
    for (name, q) in controls {
        let x = app(b(), q.clone());
        let y = app(tower(1), x.clone());
        let a = app(b(), x.clone());
        let zero_cell = apply(tower(0), [a, y]);
        let start = apply(queue_dispatch_term(q, zero_cell), suffix.clone());
        let mut state = reduce_exactly(start, 16);
        let mut max_leaves = leaves(&state);
        all_max_leaves = all_max_leaves.max(max_leaves);
        let mut addresses = Vec::new();
        let mut profile = Vec::new();
        let mut stopped = false;
        for _ in 0..16 {
            let Some((next, address)) = lo_step_with_address(&state) else {
                stopped = true;
                break;
            };
            state = next;
            let size = leaves(&state);
            assert!(size <= 250_000, "post-handoff leaf cap q={name}");
            max_leaves = max_leaves.max(size);
            all_max_leaves = all_max_leaves.max(size);
            if name == "variable" {
                assert!(occurrences(&state, 9) > 0, "control marker erased");
            }
            addresses.push(address.clone());
            profile.push((spine_arity(&state), size));
        }
        assert_eq!(
            addresses.len(),
            16,
            "incomplete post-handoff trace q={name}"
        );
        assert!(!stopped, "post-handoff path stopped early q={name}");
        println!(
            "queue_zero_post_handoff\tq={name}\tsteps={}\tstopped={stopped}\taddress_depths={:?}\tspine_leaves={profile:?}",
            addresses.len(),
            addresses.iter().map(String::len).collect::<Vec<_>>(),
        );
        println!("queue_zero_post_handoff_size\tq={name}\tmax_leaves={max_leaves}");
        all_addresses.push((name, addresses));
    }
    let reference = &all_addresses[0].1;
    let mut common_prefix = reference.len();
    for (name, addresses) in all_addresses.iter().skip(1) {
        let shared = reference
            .iter()
            .zip(addresses)
            .take_while(|(left, right)| left == right)
            .count();
        common_prefix = common_prefix.min(shared);
        println!("queue_zero_post_handoff_compare\tq={name}\tshared={shared}");
    }
    let controls_count = all_addresses.len();
    println!(
        "queue_zero_post_handoff_common_path\tcontrols={controls_count}\tcommon_redexes={common_prefix}\tfirst_divergence={}\tmax_leaves={max_leaves}\tleaf_cap=250000",
        common_prefix + 1,
        max_leaves = all_max_leaves
    );
}

/// Challenge the observed common prefix with the bounded family q = S x y z,
/// where each argument ranges over a small set of normal and active controls.
fn zero_cell_saturated_control_probe() {
    let atoms = [
        ("S", Expr::S),
        ("B", b()),
        ("T0", tower(0)),
        ("T1", tower(1)),
        ("v", Expr::Var(11)),
    ];
    let suffix = vec![tower(0), Expr::Var(12)];
    let mut reference: Option<Vec<String>> = None;
    let mut min_shared = 16usize;
    let mut cases_sharing_15 = 0usize;
    let mut max_leaves = 0usize;
    let mut first_divergence: Option<(String, usize, String, String)> = None;
    let mut cases = 0usize;

    for (x_name, x_arg) in &atoms {
        for (y_name, y_arg) in &atoms {
            for (z_name, z_arg) in &atoms {
                let name = format!("S_{x_name}_{y_name}_{z_name}");
                let q = apply(Expr::S, [x_arg.clone(), y_arg.clone(), z_arg.clone()]);
                let has_marker = occurrences(&q, 11) > 0;
                let dispatcher_x = app(b(), q.clone());
                let y = app(tower(1), dispatcher_x.clone());
                let a = app(b(), dispatcher_x.clone());
                let zero_cell = apply(tower(0), [a, y]);
                let start = apply(queue_dispatch_term(q, zero_cell), suffix.clone());
                let mut state = reduce_exactly(start, 16);
                let mut addresses = Vec::new();
                for _ in 0..16 {
                    let (next, address) = lo_step_with_address(&state)
                        .expect("saturated-control path remains reducible in the window");
                    state = next;
                    let size = leaves(&state);
                    assert!(size <= 250_000, "saturated-control leaf cap q={name}");
                    max_leaves = max_leaves.max(size);
                    if has_marker {
                        assert!(
                            occurrences(&state, 11) > 0,
                            "control marker erased q={name}"
                        );
                    }
                    addresses.push(address);
                }
                assert_eq!(addresses.len(), 16);
                cases += 1;

                if let Some(base) = &reference {
                    let shared = base
                        .iter()
                        .zip(&addresses)
                        .take_while(|(left, right)| left == right)
                        .count();
                    min_shared = min_shared.min(shared);
                    if shared >= 15 {
                        cases_sharing_15 += 1;
                    }
                    if shared < 16 && first_divergence.is_none() {
                        first_divergence = Some((
                            name,
                            shared + 1,
                            base[shared].clone(),
                            addresses[shared].clone(),
                        ));
                    }
                } else {
                    reference = Some(addresses);
                    cases_sharing_15 = 1;
                }
            }
        }
    }

    let divergence = first_divergence
        .map(|(q, step, reference, candidate)| {
            format!("q={q},step={step},reference={reference},candidate={candidate}")
        })
        .unwrap_or_else(|| "none_within_16".to_string());
    println!(
        "queue_zero_saturated_control_family\tcases={cases}\tcontrols_per_argument=5\tmin_common_redexes={min_shared}\tcases_sharing_15={cases_sharing_15}\tfirst_divergence={divergence}\tmax_leaves={max_leaves}\tleaf_cap=250000"
    );
}

/// Compare the under-applied family q = S x y against the saturated-root
/// family; this separates root arity as a candidate source of the step-16
/// address split.
fn zero_cell_partial_control_probe() {
    let atoms = [
        ("S", Expr::S),
        ("B", b()),
        ("T0", tower(0)),
        ("T1", tower(1)),
        ("v", Expr::Var(11)),
    ];
    let suffix = vec![tower(0), Expr::Var(12)];
    let mut reference: Option<Vec<String>> = None;
    let mut min_shared = 16usize;
    let mut cases_sharing_15 = 0usize;
    let mut max_leaves = 0usize;
    let mut first_divergence: Option<(String, usize, String, String)> = None;
    let mut cases = 0usize;

    for (x_name, x_arg) in &atoms {
        for (y_name, y_arg) in &atoms {
            let name = format!("S_{x_name}_{y_name}");
            let q = apply(Expr::S, [x_arg.clone(), y_arg.clone()]);
            let has_marker = occurrences(&q, 11) > 0;
            let dispatcher_x = app(b(), q.clone());
            let y = app(tower(1), dispatcher_x.clone());
            let a = app(b(), dispatcher_x.clone());
            let zero_cell = apply(tower(0), [a, y]);
            let start = apply(queue_dispatch_term(q, zero_cell), suffix.clone());
            let mut state = reduce_exactly(start, 16);
            let mut addresses = Vec::new();
            for _ in 0..16 {
                let (next, address) = lo_step_with_address(&state)
                    .expect("partial-control path remains reducible in the window");
                state = next;
                let size = leaves(&state);
                assert!(size <= 250_000, "partial-control leaf cap q={name}");
                max_leaves = max_leaves.max(size);
                if has_marker {
                    assert!(
                        occurrences(&state, 11) > 0,
                        "control marker erased q={name}"
                    );
                }
                addresses.push(address);
            }
            assert_eq!(addresses.len(), 16);
            cases += 1;

            if let Some(base) = &reference {
                let shared = base
                    .iter()
                    .zip(&addresses)
                    .take_while(|(left, right)| left == right)
                    .count();
                min_shared = min_shared.min(shared);
                if shared >= 15 {
                    cases_sharing_15 += 1;
                }
                if shared < 16 && first_divergence.is_none() {
                    first_divergence = Some((
                        name,
                        shared + 1,
                        base[shared].clone(),
                        addresses[shared].clone(),
                    ));
                }
            } else {
                reference = Some(addresses);
                cases_sharing_15 = 1;
            }
        }
    }

    let divergence = first_divergence
        .map(|(q, step, reference, candidate)| {
            format!("q={q},step={step},reference={reference},candidate={candidate}")
        })
        .unwrap_or_else(|| "none_within_16".to_string());
    println!(
        "queue_zero_partial_control_family\tcases={cases}\tcontrols_per_argument=5\tmin_common_redexes={min_shared}\tcases_sharing_15={cases_sharing_15}\tfirst_divergence={divergence}\tmax_leaves={max_leaves}\tleaf_cap=250000"
    );
}

fn zero_cell_single_argument_control_probe() {
    let atoms = [
        ("S", Expr::S),
        ("B", b()),
        ("T0", tower(0)),
        ("T1", tower(1)),
        ("v", Expr::Var(11)),
    ];
    let suffix = vec![tower(0), Expr::Var(12)];
    let mut reference: Option<Vec<String>> = None;
    let mut min_shared = 16usize;
    let mut max_leaves = 0usize;
    let mut cases = 0usize;
    for (arg_name, arg) in &atoms {
        let name = format!("S_{arg_name}");
        let q = app(Expr::S, arg.clone());
        let has_marker = occurrences(&q, 11) > 0;
        let dispatcher_x = app(b(), q.clone());
        let y = app(tower(1), dispatcher_x.clone());
        let a = app(b(), dispatcher_x.clone());
        let zero_cell = apply(tower(0), [a, y]);
        let start = apply(queue_dispatch_term(q, zero_cell), suffix.clone());
        let mut state = reduce_exactly(start, 16);
        let mut addresses = Vec::new();
        for _ in 0..16 {
            let (next, address) =
                lo_step_with_address(&state).expect("one-argument-control path remains reducible");
            state = next;
            let size = leaves(&state);
            assert!(size <= 250_000, "one-argument-control leaf cap q={name}");
            max_leaves = max_leaves.max(size);
            if has_marker {
                assert!(
                    occurrences(&state, 11) > 0,
                    "control marker erased q={name}"
                );
            }
            addresses.push(address);
        }
        cases += 1;
        if let Some(base) = &reference {
            let shared = base
                .iter()
                .zip(&addresses)
                .take_while(|(left, right)| left == right)
                .count();
            min_shared = min_shared.min(shared);
        } else {
            reference = Some(addresses);
        }
    }
    println!(
        "queue_zero_single_argument_control_family\tcases={cases}\tmin_common_redexes={min_shared}\tmax_leaves={max_leaves}\tleaf_cap=250000"
    );
}

/// Compare controls by the number of arguments on their leading S spine.
/// This tests whether the post-handoff redex position detects root arity,
/// rather than merely being uniform inside each separately chosen family.
fn zero_cell_spine_arity_probe() {
    let atoms = [
        ("S", Expr::S),
        ("B", b()),
        ("T0", tower(0)),
        ("T1", tower(1)),
        ("v", Expr::Var(11)),
    ];
    let mut controls = vec![(0usize, "S".to_string(), Expr::S)];
    for (x_name, x) in &atoms {
        controls.push((1, format!("S_{x_name}"), app(Expr::S, x.clone())));
        for (y_name, y) in &atoms {
            controls.push((
                2,
                format!("S_{x_name}_{y_name}"),
                apply(Expr::S, [x.clone(), y.clone()]),
            ));
            for (z_name, z) in &atoms {
                controls.push((
                    3,
                    format!("S_{x_name}_{y_name}_{z_name}"),
                    apply(Expr::S, [x.clone(), y.clone(), z.clone()]),
                ));
                for (w_name, w) in &atoms {
                    controls.push((
                        4,
                        format!("S_{x_name}_{y_name}_{z_name}_{w_name}"),
                        apply(Expr::S, [x.clone(), y.clone(), z.clone(), w.clone()]),
                    ));
                }
            }
        }
    }

    let suffix = vec![tower(0), Expr::Var(12)];
    let mut reference: Option<Vec<String>> = None;
    let mut class_references: [Option<Vec<String>>; 5] = [None, None, None, None, None];
    let mut counts = [0usize; 5];
    let mut min_shared = [16usize; 5];
    let mut min_within_class = [16usize; 5];
    let mut first_divergence: [Option<(usize, String)>; 5] = [None, None, None, None, None];
    let mut max_leaves = 0usize;
    for (arity, name, q) in controls {
        let dispatcher_x = app(b(), q.clone());
        let y = app(tower(1), dispatcher_x.clone());
        let a = app(b(), dispatcher_x.clone());
        let zero_cell = apply(tower(0), [a.clone(), y.clone()]);
        let start = apply(
            queue_dispatch_term(q.clone(), zero_cell.clone()),
            suffix.clone(),
        );
        let mut state = reduce_exactly(start, 16);
        // Build the exact arbitrary-control endpoint spine from the Lean
        // theorem: stored q arguments, then generated call arguments/history.
        let p = app(b(), a.clone());
        let u = apply(dispatcher_x.clone(), [p.clone(), y.clone()]);
        let v1 = apply(tower(0), [dispatcher_x.clone(), u.clone()]);
        let uy = apply(a.clone(), [y.clone(), u.clone()]);
        let q_uv1 = apply(q.clone(), [u.clone(), v1.clone()]);
        let q_py = apply(q.clone(), [p.clone(), y.clone()]);
        let py = apply(a.clone(), [y.clone(), q_py.clone()]);
        let v2 = apply(tower(0), [dispatcher_x.clone(), q_py.clone()]);
        let qv2 = apply(q.clone(), [q_py, v2.clone()]);
        let e = apply(a.clone(), [app(b(), a.clone()), y.clone()]);
        let r = apply(tower(0), [dispatcher_x.clone(), e.clone()]);
        let q_call = apply(q.clone(), [e.clone(), r.clone()]);
        let g = apply(a.clone(), [y.clone(), e]);
        let z = apply(tower(0), [dispatcher_x.clone(), zero_cell.clone()]);
        let w = apply(q.clone(), [zero_cell.clone(), z.clone()]);
        let v = apply(dispatcher_x, [y.clone(), zero_cell]);
        let mut endpoint_spine = spine_arguments(&q).into_iter().cloned().collect::<Vec<_>>();
        endpoint_spine.extend([
            p,
            y.clone(),
            v2,
            qv2,
            py,
            v1,
            q_uv1,
            uy,
            r,
            q_call,
            g,
            z,
            w,
            v,
        ]);
        endpoint_spine.extend(suffix.clone());
        let mut addresses = Vec::with_capacity(16);
        for _ in 0..16 {
            let (next, address) =
                lo_step_with_address(&state).expect("spine-arity control path remains reducible");
            if addresses.len() == 15 {
                assert_eq!(
                    state,
                    apply(Expr::S, endpoint_spine.clone()),
                    "15-step control endpoint is the expected left spine q={name}"
                );
                let expected_redex = apply(Expr::S, endpoint_spine[..3].iter().cloned());
                assert_eq!(
                    at_address(&state, &address),
                    &expected_redex,
                    "exact redex operands are the first three stored/incoming spine arguments q={name}"
                );
                let contracted = app(
                    app(endpoint_spine[0].clone(), endpoint_spine[2].clone()),
                    app(endpoint_spine[1].clone(), endpoint_spine[2].clone()),
                );
                let expected_next = apply(contracted, endpoint_spine[3..].iter().cloned());
                assert_eq!(
                    next, expected_next,
                    "exact S contractum retains the rest of the endpoint spine q={name}"
                );
            }
            state = next;
            let size = leaves(&state);
            assert!(size <= 250_000, "spine-arity leaf cap q={name}");
            max_leaves = max_leaves.max(size);
            addresses.push(address);
        }
        counts[arity] += 1;
        if let Some(class_base) = &class_references[arity] {
            let class_shared = class_base
                .iter()
                .zip(&addresses)
                .take_while(|(left, right)| left == right)
                .count();
            min_within_class[arity] = min_within_class[arity].min(class_shared);
        } else {
            class_references[arity] = Some(addresses.clone());
        }
        if let Some(base) = &reference {
            let shared = base
                .iter()
                .zip(&addresses)
                .take_while(|(left, right)| left == right)
                .count();
            min_shared[arity] = min_shared[arity].min(shared);
            if shared < 16 && first_divergence[arity].is_none() {
                first_divergence[arity] = Some((shared + 1, addresses[shared].clone()));
            }
        } else {
            reference = Some(addresses);
        }
        if arity <= 2 {
            // Check whether the exact small-arity endpoint residual returns
            // to the existing queue-dispatch grammar in the next 64 steps.
            let mut continuation = state.clone();
            let mut first_reentry = None;
            let mut observed_steps = 0usize;
            for step in 0..=64 {
                if let Some((next_q, next_cell)) = queue_dispatch_parameters(&continuation) {
                    first_reentry = Some((step, next_q, next_cell));
                    break;
                }
                if step == 64 || leaves(&continuation) > 250_000 {
                    observed_steps = step;
                    break;
                }
                let Some(next) = lo_step(&continuation) else {
                    observed_steps = step;
                    break;
                };
                continuation = next;
                observed_steps = step + 1;
            }
            let reentry_detail = first_reentry.as_ref().map(|(step, next_q, next_cell)| {
                format!(
                    "step={step},q_leaves={},cell_leaves={},tower_cell={:?},cell_spine={},suffix_args={},q={},cell={}",
                    leaves(next_q),
                    leaves(next_cell),
                    archive_counter_cell_decomposition(next_cell)
                        .as_ref()
                        .map(|(level, a, y)| (*level, leaves(a), leaves(y))),
                    spine_arity(next_cell),
                    spine_arguments(&continuation).len().saturating_sub(4),
                    pretty_labeled(next_q, &[], 10),
                    pretty_labeled(
                        next_cell,
                        &[],
                        if name == "S_T0_T1" || name == "S_T1_T1" {
                            100
                        } else {
                            12
                        },
                    ),
                )
            });
            println!(
                "queue_zero_exact_endpoint_reentry\tq={name}\tstored_S_arity={arity}\tfirst_dispatch_form={reentry_detail:?}\tsteps_observed={observed_steps}\tfinal_leaves={}\tleaf_cap=250000",
                leaves(&continuation),
            );
            if let Some((first_step, mut active_q, mut active_cell)) = first_reentry {
                let mut chain_state = continuation;
                for transition in 1..=4 {
                    let mut found = None;
                    let mut steps_taken = 0usize;
                    for step in 1..=128 {
                        if leaves(&chain_state) > 250_000 {
                            break;
                        }
                        let Some(next) = lo_step(&chain_state) else {
                            break;
                        };
                        chain_state = next;
                        steps_taken = step;
                        if let Some((next_q, next_cell)) = queue_dispatch_parameters(&chain_state) {
                            found = Some((next_q, next_cell));
                            break;
                        }
                    }
                    if let Some((next_q, next_cell)) = found {
                        let old_decomp = archive_counter_cell_decomposition(&active_cell);
                        let next_decomp = archive_counter_cell_decomposition(&next_cell);
                        let next_spine_args = spine_arguments(&next_cell)
                            .into_iter()
                            .map(|arg| format!("{}:{}", leaves(arg), pretty_labeled(arg, &[], 10)))
                            .collect::<Vec<_>>();
                        let decomp_summary = old_decomp.as_ref().zip(next_decomp.as_ref()).map(
                            |((old_level, old_a, old_y), (next_level, next_a, next_y))| {
                                (old_level, next_level, old_a == next_a, old_y == next_y)
                            },
                        );
                        println!(
                            "queue_zero_endpoint_reentry_chain\tq={name}\tfirst_reentry_step={first_step}\ttransition={transition}\tlo_steps={steps_taken}\tq_preserved={}\tcell_preserved={}\ttower_cell={decomp_summary:?}\tq_leaves={}\tcell_leaves={}\tcell_spine_args={next_spine_args:?}\tsuffix_args={}\tstate_leaves={}\tcell={}",
                            next_q == active_q,
                            next_cell == active_cell,
                            leaves(&next_q),
                            leaves(&next_cell),
                            spine_arguments(&chain_state).len().saturating_sub(4),
                            leaves(&chain_state),
                            if name == "S_T0_T1" || name == "S_T1_T1" {
                                pretty_labeled(&next_cell, &[], 100)
                            } else {
                                String::new()
                            },
                        );
                        active_q = next_q;
                        active_cell = next_cell;
                    } else {
                        println!(
                            "queue_zero_endpoint_reentry_chain\tq={name}\tfirst_reentry_step={first_step}\ttransition={transition}\tlo_steps={steps_taken}\treentry=None\tstate_leaves={}\tleaf_cap=250000",
                            leaves(&chain_state),
                        );
                        break;
                    }
                }
            }
        }
    }
    for arity in 0..=4 {
        let divergence = first_divergence[arity]
            .as_ref()
            .map(|(step, address)| format!("step={step},address={address},depth={}", address.len()))
            .unwrap_or_else(|| "none_within_16".to_string());
        println!(
            "queue_zero_spine_arity_family\tleading_S_arguments={arity}\tcases={}\tmin_common_with_q_S={}\tmin_common_within_class={}\tfirst_divergence={divergence}\tmax_leaves={max_leaves}\tleaf_cap=250000",
            counts[arity], min_shared[arity], min_within_class[arity]
        );
    }
}

/// Hypothesis-directed search over controls `S T_i T_j` for exact returns to
/// the queue dispatcher. This small tower-pair family tests whether the
/// observed short re-entry chains lengthen with the input counters.
fn zero_cell_tower_pair_reentry_probe() {
    let suffix = vec![tower(0), Expr::Var(12)];
    let mut cases = 0usize;
    let mut cases_with_reentry = 0usize;
    let mut max_observed_leaves = 0usize;
    for i in 0..=8 {
        for j in 0..=8 {
            let q = apply(Expr::S, [tower(i), tower(j)]);
            let x = app(b(), q.clone());
            let y = app(tower(1), x.clone());
            let a = app(b(), x.clone());
            let zero_cell = apply(tower(0), [a, y]);
            let start = apply(queue_dispatch_term(q.clone(), zero_cell), suffix.clone());
            let mut state = reduce_exactly(start, 16);
            for _ in 0..16 {
                let Some(next) = lo_step(&state) else {
                    break;
                };
                state = next;
            }

            let mut previous_q: Option<Expr> = None;
            let mut previous_cell: Option<Expr> = None;
            let mut active_a: Option<Expr> = None;
            let mut active_y: Option<Expr> = None;
            let mut outer_b_depth = 0usize;
            let mut cell_b_depth = 0usize;
            let mut found_count = 0usize;
            let mut search_steps = 0usize;
            for transition in 0..=8 {
                let mut found = None;
                for step in 0..=128 {
                    let steps_since_previous = step + usize::from(transition > 0);
                    if steps_since_previous > 128 {
                        break;
                    }
                    if steps_since_previous > 0 {
                        let Some(next) = lo_step(&state) else {
                            search_steps = steps_since_previous;
                            break;
                        };
                        state = next;
                    }
                    if leaves(&state) > 250_000 {
                        search_steps = steps_since_previous;
                        break;
                    }
                    if let Some((next_q, next_cell)) = queue_dispatch_parameters(&state) {
                        found = Some((steps_since_previous, next_q, next_cell));
                        search_steps = steps_since_previous;
                        break;
                    }
                    if steps_since_previous == 128 {
                        search_steps = steps_since_previous;
                        break;
                    }
                }
                let Some((step, next_q, next_cell)) = found else {
                    if transition == 0 {
                        println!(
                            "queue_zero_tower_pair_reentry\ti={i}\tj={j}\treentries=0\tsearch_steps={search_steps}\tstate_leaves={}\tleaf_cap=250000",
                            leaves(&state),
                        );
                    }
                    break;
                };
                found_count += 1;
                max_observed_leaves = max_observed_leaves.max(leaves(&state));
                if j == 1 && transition == 0 {
                    // Candidate exact first-return identities inferred from
                    // the earlier shape output. Assert the trees, not just
                    // their leaf counts or parser match.
                    let expected_q = app(b(), app(b(), q.clone()));
                    let expected_x = app(b(), expected_q.clone());
                    let expected_a = app(b(), expected_x.clone());
                    let expected_y = app(tower(1), expected_x.clone());
                    let expected_cell =
                        apply(app(expected_x, expected_a.clone()), [expected_y.clone()]);
                    assert_eq!(next_q, expected_q, "first-return control tree at i={i}");
                    assert_eq!(next_cell, expected_cell, "first-return cell tree at i={i}");
                    outer_b_depth = 2;
                    cell_b_depth = outer_b_depth + 1;
                    active_a = Some(expected_a);
                    active_y = Some(expected_y);
                }
                if j == 1 && transition > 0 {
                    if let Some(old_q) = previous_q.as_ref() {
                        if &next_q != old_q {
                            assert_eq!(
                                next_q,
                                app(b(), old_q.clone()),
                                "q-increment tree at i={i}, transition={transition}"
                            );
                            assert_eq!(
                                next_cell,
                                expected_queue_cell(&next_q),
                                "rebuilt cell tree at i={i}, transition={transition}"
                            );
                            outer_b_depth += 1;
                            cell_b_depth = outer_b_depth + 1;
                            let (_, a, y) = queue_cell_components(&next_q);
                            active_a = Some(a);
                            active_y = Some(y);
                        } else {
                            assert!(
                                cell_b_depth > 0,
                                "cell countdown underflow at i={i}, transition={transition}"
                            );
                            cell_b_depth -= 1;
                            let expected_cell = apply(
                                app(
                                    b_iter(cell_b_depth, q.clone()),
                                    active_a
                                        .as_ref()
                                        .expect("active A follows first return")
                                        .clone(),
                                ),
                                [active_y
                                    .as_ref()
                                    .expect("active Y follows first return")
                                    .clone()],
                            );
                            assert_eq!(
                                next_cell, expected_cell,
                                "cell B-prefix countdown at i={i}, transition={transition}"
                            );
                        }
                    }
                }
                println!(
                    "queue_zero_tower_pair_reentry\ti={i}\tj={j}\treentry={}\tsteps={step}\tq_preserved={:?}\tcell_preserved={:?}\tq_leaves={}\tcell_leaves={}\tcell_spine={}\tsuffix_args={}\tstate_leaves={}",
                    found_count,
                    previous_q.as_ref().map(|old| old == &next_q),
                    previous_cell.as_ref().map(|old| old == &next_cell),
                    leaves(&next_q),
                    leaves(&next_cell),
                    spine_arity(&next_cell),
                    spine_arguments(&state).len().saturating_sub(4),
                    leaves(&state),
                );
                previous_q = Some(next_q);
                previous_cell = Some(next_cell);
                if transition == 0 {
                    cases_with_reentry += 1;
                }
            }
            cases += 1;
            if found_count == 0 {
                max_observed_leaves = max_observed_leaves.max(leaves(&state));
            }
        }
    }
    println!(
        "queue_zero_tower_pair_reentry_summary\tcases={cases}\tcases_with_initial_reentry={cases_with_reentry}\tmax_observed_leaves={max_observed_leaves}\tleaf_cap=250000"
    );
}

/// Extend only the observed `S T_i T_1` line beyond the small matrix to test
/// whether its re-entry delay follows an unbounded linear pattern.
fn zero_cell_tower_pair_j1_extension_probe() {
    let suffix = vec![tower(0), Expr::Var(12)];
    for i in [0usize, 1, 8, 16, 32, 40, 48, 56, 64] {
        let q = apply(Expr::S, [tower(i), tower(1)]);
        let x = app(b(), q.clone());
        let y = app(tower(1), x.clone());
        let a = app(b(), x.clone());
        let zero_cell = apply(tower(0), [a, y]);
        let start = apply(queue_dispatch_term(q.clone(), zero_cell), suffix.clone());
        let mut state = reduce_exactly(start, 32);
        let budget = 128 + 16 * i;
        let mut previous_q: Option<Expr> = None;
        let mut previous_cell: Option<Expr> = None;
        let mut active_a: Option<Expr> = None;
        let mut active_y: Option<Expr> = None;
        let mut outer_b_depth = 0usize;
        let mut cell_b_depth = 0usize;
        let mut found_count = 0usize;
        let transition_limit = if i <= 32 { 24 } else { 0 };
        for transition in 0..=transition_limit {
            let mut found = None;
            for step in 0..=budget {
                let elapsed = step + usize::from(transition > 0);
                if elapsed > budget {
                    break;
                }
                if elapsed > 0 {
                    if leaves(&state) > 250_000 {
                        break;
                    }
                    let Some(next) = lo_step(&state) else {
                        break;
                    };
                    state = next;
                }
                if leaves(&state) > 250_000 {
                    break;
                }
                if let Some((next_q, next_cell)) = queue_dispatch_parameters(&state) {
                    found = Some((elapsed, next_q, next_cell));
                    break;
                }
            }
            let Some((steps, next_q, next_cell)) = found else {
                println!(
                    "queue_zero_tower_pair_j1_extension\ti={i}\ttransition={transition}\tno_reentry=true\tbudget={budget}\tstate_leaves={}\tleaf_cap=250000",
                    leaves(&state),
                );
                break;
            };
            found_count += 1;
            if transition == 0 {
                let expected_q = app(b(), app(b(), q.clone()));
                let expected_x = app(b(), expected_q.clone());
                let expected_a = app(b(), expected_x.clone());
                let expected_y = app(tower(1), expected_x.clone());
                let expected_cell =
                    apply(app(expected_x, expected_a.clone()), [expected_y.clone()]);
                assert_eq!(next_q, expected_q, "first-return control tree at i={i}");
                assert_eq!(next_cell, expected_cell, "first-return cell tree at i={i}");
                outer_b_depth = 2;
                cell_b_depth = outer_b_depth + 1;
                active_a = Some(expected_a);
                active_y = Some(expected_y);
            } else if let Some(old_q) = previous_q.as_ref() {
                if &next_q != old_q {
                    assert_eq!(
                        next_q,
                        app(b(), old_q.clone()),
                        "q-increment tree at i={i}, transition={transition}"
                    );
                    assert_eq!(
                        next_cell,
                        expected_queue_cell(&next_q),
                        "rebuilt cell tree at i={i}, transition={transition}"
                    );
                    outer_b_depth += 1;
                    cell_b_depth = outer_b_depth + 1;
                    let (_, a, y) = queue_cell_components(&next_q);
                    active_a = Some(a);
                    active_y = Some(y);
                } else {
                    assert!(
                        cell_b_depth > 0,
                        "cell countdown underflow at i={i}, transition={transition}"
                    );
                    cell_b_depth -= 1;
                    let expected_cell = apply(
                        app(
                            b_iter(cell_b_depth, q.clone()),
                            active_a
                                .as_ref()
                                .expect("active A follows first return")
                                .clone(),
                        ),
                        [active_y
                            .as_ref()
                            .expect("active Y follows first return")
                            .clone()],
                    );
                    assert_eq!(
                        next_cell, expected_cell,
                        "cell B-prefix countdown at i={i}, transition={transition}"
                    );
                }
            }
            println!(
                "queue_zero_tower_pair_j1_extension\ti={i}\ttransition={transition}\treentry={found_count}\tsteps={steps}\tq_preserved={:?}\tcell_preserved={:?}\tq_leaves={}\tcell_leaves={}\tsuffix_args={}\tstate_leaves={}\tbudget={budget}",
                previous_q.as_ref().map(|old| old == &next_q),
                previous_cell.as_ref().map(|old| old == &next_cell),
                leaves(&next_q),
                leaves(&next_cell),
                spine_arguments(&state).len().saturating_sub(4),
                leaves(&state),
            );
            previous_q = Some(next_q);
            previous_cell = Some(next_cell);
        }
    }
}

/// A wider, input-directed observation window for the second stored tower
/// level. The earlier 0..=8 matrix reached only 128 post-prefix steps; this
/// checks a small j>1 slice to 512 steps without growing the leaf frontier.
fn zero_cell_tower_pair_j_gt_one_probe() {
    let suffix = vec![tower(0), Expr::Var(12)];
    for i in 0..=4 {
        for j in 2..=4 {
            let q = apply(Expr::S, [tower(i), tower(j)]);
            let x = app(b(), q.clone());
            let y = app(tower(1), x.clone());
            let a = app(b(), x.clone());
            let zero_cell = apply(tower(0), [a, y]);
            let start = apply(queue_dispatch_term(q, zero_cell), suffix.clone());
            let mut state = reduce_exactly(start, 32);
            let mut result = None;
            let mut stopped_at = 0usize;
            for step in 0..=512 {
                stopped_at = step;
                if leaves(&state) > 250_000 {
                    break;
                }
                if let Some((next_q, next_cell)) = queue_dispatch_parameters(&state) {
                    result = Some((step, next_q, next_cell));
                    break;
                }
                if step == 512 {
                    break;
                }
                let Some(next) = lo_step(&state) else {
                    break;
                };
                state = next;
            }
            let summary = result
                .as_ref()
                .map(|(step, next_q, next_cell)| (*step, leaves(next_q), leaves(next_cell)));
            println!(
                "queue_zero_tower_pair_j_gt_one\ti={i}\tj={j}\tfirst_dispatch={summary:?}\tsteps_observed={stopped_at}\tstate_leaves={}\tleaf_cap=250000",
                leaves(&state),
            );
        }
    }
}

/// Isolate the terminal cell `q0 A Y` after the B-prefix countdown. Test the
/// predicted `8i+10` return cost and the exact `q -> B q`, rebuilt-cell trees
/// for several outer B-prefix depths.
fn zero_cell_tower_pair_terminal_macro_probe() {
    let suffix = vec![tower(0), Expr::Var(12)];
    for i in 0..=32 {
        let base = apply(Expr::S, [tower(i), tower(1)]);
        let expected_steps = 8 * i + 10;
        let depths: Vec<usize> = if i <= 8 { (2..=4).collect() } else { vec![2] };
        for outer_depth in depths {
            let q = b_iter(outer_depth, base.clone());
            let x = app(b(), q.clone());
            let a = app(b(), x.clone());
            let y = app(tower(1), x.clone());
            let base_cell = apply(app(base.clone(), a.clone()), [y.clone()]);
            let z = app(app(tower(0), x.clone()), base_cell.clone());
            let q_cell = app(app(q.clone(), base_cell.clone()), z.clone());
            let g = app(app(x.clone(), y.clone()), base_cell.clone());
            let next_q = app(b(), q.clone());
            let next_x = app(b(), next_q.clone());
            let next_y = app(tower(1), next_x.clone());
            let next_cell = apply(app(next_x.clone(), app(b(), next_x.clone())), [next_y]);
            let mut expected_suffix = Vec::new();
            for level in 0..i {
                expected_suffix.extend(terminal_runtime_record(level, &a, &x));
            }
            expected_suffix.extend([y, z, q_cell, g]);
            expected_suffix.extend(suffix.clone());
            let expected_state = apply(
                queue_dispatch_term(next_q.clone(), next_cell.clone()),
                expected_suffix,
            );
            let start = apply(queue_dispatch_term(q.clone(), base_cell), suffix.clone());
            let mut state = start;
            let mut found = None;
            for step in 1..=expected_steps {
                let Some(next) = lo_step(&state) else {
                    break;
                };
                state = next;
                assert!(leaves(&state) <= 250_000, "terminal macro leaf cap i={i}");
                if let Some((next_q, next_cell)) = queue_dispatch_parameters(&state) {
                    found = Some((step, next_q, next_cell));
                    break;
                }
            }
            let (steps, next_q, next_cell) =
                found.expect("terminal cell should return within predicted budget");
            assert_eq!(steps, expected_steps, "terminal macro cost i={i}");
            assert_eq!(next_q, app(b(), q.clone()), "terminal q increment i={i}");
            assert_eq!(
                next_cell,
                expected_queue_cell(&next_q),
                "terminal active-cell reset i={i}"
            );
            assert_eq!(state, expected_state, "full terminal return state i={i}");
            println!(
                "queue_zero_tower_pair_terminal_macro\ti={i}\touter_b_depth={outer_depth}\tsteps={steps}\tq_leaves={}\tcell_leaves={}\tstate_leaves={}",
                leaves(&next_q),
                leaves(&next_cell),
                leaves(&state),
            );
        }
    }
}

fn terminal_macro_internal_trace_probe() {
    let expected_addresses = [
        vec![
            "LLL", "LL", "LLLL", "LLL", "LLLL", "LLL", "LLLLLL", "LLLLLLL", "LLLLLLL", "LLLLLL",
        ],
        vec![
            "LLL",
            "LL",
            "LLLL",
            "LLL",
            "LLLL",
            "LLL",
            "LLLLLL",
            "LLLLLLL",
            "LLLLLL",
            "LLLLLLL",
            "LLLLLL",
            "LLLLLLLL",
            "LLLLLLL",
            "LLLLLLLL",
            "LLLLLLL",
            "LLLLLLLLLL",
            "LLLLLLLLLL",
            "LLLLLLLLL",
        ],
    ];
    for i in 0..=1 {
        let base = apply(Expr::S, [tower(i), tower(1)]);
        let q = b_iter(2, base.clone());
        let x = app(b(), q.clone());
        let a = app(b(), x.clone());
        let y = app(tower(1), x.clone());
        let cell = apply(app(base.clone(), a.clone()), [y.clone()]);
        let aliases = [
            (cell.clone(), 42),
            (a.clone(), 43),
            (y.clone(), 44),
            (x.clone(), 45),
            (q.clone(), 46),
            (base.clone(), 47),
            (tower(i), 48),
        ];
        let mut state = apply(
            queue_dispatch_term(q.clone(), cell),
            vec![tower(0), Expr::Var(12)],
        );
        println!(
            "terminal_macro_state\ti={i}\tstep=0\t{}",
            render_terminal_aliases(&canonicalize_terminal_stage(&state, &aliases))
        );
        let mut addresses = Vec::new();
        for step in 1..=(8 * i + 10) {
            let (next, address) = lo_step_with_address(&state).expect("terminal trace continues");
            addresses.push(address);
            state = next;
            println!(
                "terminal_macro_state\ti={i}\tstep={step}\t{}",
                render_terminal_aliases(&canonicalize_terminal_stage(&state, &aliases))
            );
        }
        assert_eq!(
            addresses,
            expected_addresses[i]
                .iter()
                .map(|s| s.to_string())
                .collect::<Vec<_>>()
        );
        println!("terminal_macro_internal_trace\ti={i}\tsteps={}\tall_left_spine=true\taddresses={addresses:?}", addresses.len());
    }
}

fn terminal_second_dispatch_probe() {
    for i in 0..=8 {
        let base = app(app(Expr::S, tower(i)), tower(1));
        let q = b_iter(2, base.clone());
        let x = app(b(), q.clone());
        let a = app(b(), x.clone());
        let y = app(tower(1), x.clone());
        let cell = apply(app(base, a), [y]);
        let mut state = apply(queue_dispatch_term(q.clone(), cell), Vec::<Expr>::new());
        let first_steps = 8 * i + 10;
        for _ in 0..first_steps {
            state = lo_step(&state).expect("first terminal return continues");
            assert!(leaves(&state) <= 250_000, "first return leaf cap i={i}");
        }
        let (q1, cell1) =
            queue_dispatch_parameters(&state).expect("first return has queue-dispatch shape");
        assert_eq!(q1, app(b(), q.clone()), "first q increment i={i}");
        assert_eq!(cell1, expected_queue_cell(&q1), "first cell reset i={i}");

        let mut previous_q = q1.clone();
        let mut state = state;
        let mut q_changes = 0;
        let mut stopped = "step-budget";
        for step in 1..=512 {
            let Some(next) = lo_step(&state) else {
                stopped = "normal-form";
                break;
            };
            state = next;
            if leaves(&state) > 250_000 {
                stopped = "leaf-cap";
                break;
            }
            if let Some((q_now, cell_now)) = queue_dispatch_parameters(&state) {
                if q_now != previous_q {
                    q_changes += 1;
                    let expected_step = 4 * q_changes * q_changes + (38 + 8 * i) * q_changes;
                    assert_eq!(step, expected_step, "second return delay i={i}");
                    assert_eq!(
                        q_now,
                        app(b(), previous_q.clone()),
                        "second q increment i={i}"
                    );
                    assert_eq!(
                        cell_now,
                        expected_queue_cell(&q_now),
                        "second cell reset i={i}"
                    );
                    println!(
                        "terminal_second_dispatch\ti={i}\tstep={step}\tq_change={q_changes}\tq_leaves={}\tcell_leaves={}\tstate_leaves={}",
                        leaves(&q_now), leaves(&cell_now), leaves(&state)
                    );
                    previous_q = q_now;
                }
            }
        }
        let expected_changes = (1..=512)
            .take_while(|n| 4 * n * n + (38 + 8 * i) * n <= 512)
            .count();
        assert_eq!(q_changes, expected_changes, "second return count i={i}");
        println!(
            "terminal_second_dispatch_summary\ti={i}\tsteps_scanned=512\tq_changes={q_changes}\tquadratic_delay=4n^2+({})n\tstop={stopped}\tfinal_leaves={}",
            38 + 8 * i,
            leaves(&state)
        );
    }
}

fn canonical_alternate_step_probe() {
    let q_values = [
        ("S", Expr::S),
        ("var", Expr::Var(0)),
        ("B", b()),
        ("T0", tower(0)),
        ("T1", tower(1)),
        ("applied", app(Expr::S, Expr::Var(9))),
    ];
    let mut cases = 0;
    let mut maximum_leaves = 0;
    for (q_name, q) in &q_values {
        let canonical = expected_queue_cell(q);
        for suffix_len in 0..=3 {
            let suffix = (0..suffix_len)
                .map(|n| Expr::Var(20 + n as u8))
                .collect::<Vec<_>>();
            let state = apply(
                queue_dispatch_term(q.clone(), canonical.clone()),
                suffix.clone(),
            );
            let (parsed_q, parsed_cell) =
                queue_dispatch_parameters(&state).expect("canonical dispatcher prefix parses");
            assert_eq!(parsed_q, *q);
            assert_eq!(parsed_cell, canonical);
            let address = format!("{}RL", "L".repeat(suffix_len));
            let redex = at_address(&state, &address);
            let broken_left = root_contract(redex).expect("RL is the internal Bq redex");
            let changed = replace_at_address(&state, &address, broken_left);
            let (_, a, y) = queue_cell_components(q);
            let expected_broken =
                apply(app(app(Expr::S, a.clone()), app(q.clone(), a.clone())), [y]);
            assert_eq!(
                changed,
                apply(
                    queue_dispatch_term(q.clone(), expected_broken.clone()),
                    suffix.clone()
                )
            );
            let (changed_q, broken_cell) =
                queue_dispatch_parameters(&changed).expect("outer dispatcher prefix still parses");
            assert_eq!(changed_q, *q, "control preserved for {q_name}");
            assert_eq!(broken_cell, expected_broken);
            assert_eq!(spine_arity(&canonical), 4);
            assert_eq!(spine_arity(&broken_cell), 3);
            assert_ne!(broken_cell, canonical);
            for (_, candidate_q) in &q_values {
                assert_ne!(broken_cell, expected_queue_cell(candidate_q));
            }
            assert_eq!(leaves(&changed), leaves(&state) + leaves(&a) - 1);
            maximum_leaves = maximum_leaves.max(leaves(&changed));
            cases += 1;
        }
    }
    assert_eq!(cases, 24);
    println!(
        "canonical_alternate_step\tcases={cases}\tredex_address=L^suffix_len.RL\tcanonical_arity=4\tbroken_arity=3\tcontrol_and_suffix_preserved=true\tmaximum_leaves={maximum_leaves}"
    );
}

fn canonicalize_terminal_stage(term: &Expr, labels: &[(Expr, u8)]) -> Expr {
    if let Some((_, marker)) = labels.iter().find(|(needle, _)| needle == term) {
        return Expr::Var(*marker);
    }
    match term {
        Expr::S | Expr::Var(_) => term.clone(),
        Expr::App(left, right) => app(
            canonicalize_terminal_stage(left, labels),
            canonicalize_terminal_stage(right, labels),
        ),
    }
}

fn render_terminal_aliases(term: &Expr) -> String {
    if *term == tower(0) {
        return "T0".to_string();
    }
    if *term == tower(1) {
        return "T1".to_string();
    }
    if *term == b() {
        return "B".to_string();
    }
    match term {
        Expr::S => "S".to_string(),
        Expr::Var(42) => "cell".to_string(),
        Expr::Var(43) => "a".to_string(),
        Expr::Var(44) => "y".to_string(),
        Expr::Var(45) => "x".to_string(),
        Expr::Var(46) => "q".to_string(),
        Expr::Var(47) => "base".to_string(),
        Expr::Var(48) => "Ti".to_string(),
        Expr::Var(49) => "Ti1".to_string(),
        Expr::Var(50) => "Ti2".to_string(),
        Expr::Var(index) => format!("h{index}"),
        Expr::App(left, right) => format!(
            "({} {})",
            render_terminal_aliases(left),
            render_terminal_aliases(right)
        ),
    }
}

fn terminal_history_record(i: usize) -> Vec<Expr> {
    let a = Expr::Var(43);
    let x = Expr::Var(45);
    let t0a = app(tower(0), a.clone());
    let t1a = app(tower(1), a);
    let c = app(app(tower(i), Expr::Var(43)), t1a.clone());
    let z = app(t0a, c.clone());
    let w = app(app(x.clone(), c.clone()), z.clone());
    let v = app(app(x, t1a), c);
    vec![z, w, v]
}

fn terminal_runtime_record(i: usize, a: &Expr, x: &Expr) -> Vec<Expr> {
    let t0a = app(tower(0), a.clone());
    let t1a = app(tower(1), a.clone());
    let c = apply(tower(i), [a.clone(), t1a.clone()]);
    let z = app(t0a, c.clone());
    let w = app(app(x.clone(), c.clone()), z.clone());
    let v = app(app(x.clone(), t1a), c);
    vec![z, w, v]
}

fn terminal_runtime_state(
    seed: usize,
    remaining: usize,
    a: &Expr,
    x: &Expr,
    y: &Expr,
    q: &Expr,
    cell: &Expr,
) -> Expr {
    let t0a = app(tower(0), a.clone());
    let t1a = app(tower(1), a.clone());
    let c = apply(tower(remaining), [a.clone(), t1a.clone()]);
    let z = app(t0a, c.clone());
    let v = app(app(x.clone(), t1a), c.clone());
    let mut args = vec![c.clone(), app(x.clone(), c), z, v];
    for level in remaining + 1..seed {
        args.extend(terminal_runtime_record(level, a, x));
    }
    let t0x = app(tower(0), x.clone());
    args.extend([
        y.clone(),
        app(t0x.clone(), cell.clone()),
        app(app(q.clone(), cell.clone()), app(t0x, cell.clone())),
        app(app(x.clone(), y.clone()), cell.clone()),
        tower(0),
        Expr::Var(12),
    ]);
    apply(Expr::S, args)
}

fn terminal_positive_macro_state(remaining: usize, a: &Expr, x: &Expr, suffix: Vec<Expr>) -> Expr {
    let t0a = app(tower(0), a.clone());
    let t1a = app(tower(1), a.clone());
    let cell = apply(tower(remaining), [a.clone(), t1a.clone()]);
    let z = app(t0a, cell.clone());
    let v = app(app(x.clone(), t1a), cell.clone());
    let mut args = vec![cell.clone(), app(x.clone(), cell), z, v];
    args.extend(suffix);
    apply(Expr::S, args)
}

fn terminal_zero_boundary_trace_case(
    label: &str,
    x: Expr,
    suffix: Vec<Expr>,
) -> Vec<(String, usize)> {
    let a = app(b(), x.clone());
    let t1a = app(tower(1), a.clone());
    let c0 = app(app(tower(0), a.clone()), t1a.clone());
    let z0 = app(app(tower(0), a.clone()), c0.clone());
    let record_middle = app(app(x.clone(), c0.clone()), z0.clone());
    let v0 = app(app(x.clone(), t1a.clone()), c0.clone());
    let initial = terminal_positive_macro_state(0, &a, &x, suffix.clone());
    let zero_tail = app(app(a.clone(), app(b(), a.clone())), t1a.clone());
    let mut expected_args = vec![z0, record_middle, v0];
    expected_args.extend(suffix.clone());
    let expected_endpoint = apply(
        app(
            app(t1a.clone(), zero_tail.clone()),
            app(app(a.clone(), t1a), zero_tail.clone()),
        ),
        expected_args.clone(),
    );
    let endpoint = reduce_exactly(initial.clone(), 6);
    assert_eq!(
        endpoint, expected_endpoint,
        "six-step zero boundary endpoint"
    );
    let right_arg = app(app(a.clone(), app(tower(1), a.clone())), zero_tail.clone());
    let mut after_iterator_args = vec![right_arg.clone()];
    after_iterator_args.extend(expected_args.clone());
    let expected_after_iterator = apply(
        app(
            app(a.clone(), zero_tail.clone()),
            app(app(tower(0), a.clone()), zero_tail.clone()),
        ),
        after_iterator_args,
    );
    assert_eq!(
        reduce_exactly(endpoint.clone(), 2),
        expected_after_iterator,
        "two-step leading positive tower invocation"
    );
    let predecessor = app(app(tower(0), a.clone()), zero_tail.clone());
    let mut after_b_iterator_args = vec![right_arg.clone()];
    after_b_iterator_args.extend(expected_args);
    let expected_after_b_iterator = apply(
        app(
            app(zero_tail.clone(), predecessor.clone()),
            app(app(x.clone(), zero_tail.clone()), predecessor.clone()),
        ),
        after_b_iterator_args,
    );
    let observed_after_b_iterator = reduce_exactly(initial, 10);
    let diagnostic_labels = [
        ("a", &a),
        ("x", &x),
        ("U", &zero_tail),
        ("P", &predecessor),
        ("R", &right_arg),
    ];
    assert!(
        observed_after_b_iterator == expected_after_b_iterator,
        "two further contractions to the tail-headed continuation: actual={}, expected={}",
        pretty_labeled(&observed_after_b_iterator, &diagnostic_labels, 12),
        pretty_labeled(&expected_after_b_iterator, &diagnostic_labels, 12)
    );

    let is_positive_macro = |term: &Expr| {
        let mut head = term;
        while let Expr::App(left, _) = head {
            head = left;
        }
        if *head != Expr::S {
            return false;
        }
        let args = spine_arguments(term);
        (0..=32).any(|level| {
            let cell = apply(tower(level), [a.clone(), app(tower(1), a.clone())]);
            let expected = [
                cell.clone(),
                app(x.clone(), cell.clone()),
                app(app(tower(0), a.clone()), cell.clone()),
                app(app(x.clone(), app(tower(1), a.clone())), cell),
            ];
            args.len() >= expected.len()
                && args
                    .iter()
                    .zip(expected.iter())
                    .all(|(actual, wanted)| *actual == wanted)
        })
    };

    let mut state = endpoint;
    let initial_leaves = leaves(&state);
    let mut addresses = Vec::new();
    let mut leaf_deltas = Vec::new();
    let mut spine_arities = Vec::new();
    let mut macro_returns = 0usize;
    let mut seen = std::collections::HashSet::new();
    seen.insert(state.clone());
    let mut cycle_at = None;
    let mut normal_form = false;
    for step in 0..128 {
        if is_positive_macro(&state) {
            macro_returns += 1;
        }
        let Some((next, address)) = lo_step_with_address(&state) else {
            normal_form = true;
            break;
        };
        addresses.push(address);
        spine_arities.push(spine_arguments(&state).len());
        let previous_leaves = leaves(&state);
        state = next;
        leaf_deltas.push(leaves(&state) - previous_leaves);
        if !seen.insert(state.clone()) {
            cycle_at = Some(step + 1);
            break;
        }
    }
    let first_addresses: Vec<_> = addresses.iter().take(16).collect();
    let last_addresses: Vec<_> = addresses.iter().rev().take(8).rev().collect();
    let minimum_spine = spine_arities.iter().min().copied().unwrap_or_default();
    let maximum_spine = spine_arities.iter().max().copied().unwrap_or_default();
    let delta_prefix = &leaf_deltas[..leaf_deltas.len().min(32)];
    let delta_period = (1..=leaf_deltas.len().min(32)).find(|period| {
        leaf_deltas
            .iter()
            .enumerate()
            .all(|(index, delta)| *delta == leaf_deltas[index % period])
    });
    println!(
        "terminal_zero_boundary\tcase={label}\tsuffix_length={}\tboundary_steps=6\tpost_boundary_steps={}\tfirst_addresses={first_addresses:?}\tlast_addresses={last_addresses:?}\tleaf_deltas_first32={delta_prefix:?}\tdelta_period_up_to32={delta_period:?}\tspine_arity_range={minimum_spine}..{maximum_spine}\tpositive_macro_prefix_hits={macro_returns}\texact_state_cycle_at={cycle_at:?}\tnormal_form={normal_form}\tleaves={initial_leaves}->{}\tfinal_spine_arity={}",
        suffix.len(),
        addresses.len(),
        leaves(&state),
        spine_arguments(&state).len()
    );
    addresses.into_iter().zip(leaf_deltas).collect()
}

fn terminal_zero_boundary_probe() {
    let x0 = Expr::Var(45);
    let a0 = app(b(), x0.clone());
    let history_trace = terminal_zero_boundary_trace_case(
        "inert_x_record_suffix",
        x0.clone(),
        terminal_runtime_record(1, &a0, &x0),
    );
    let empty_trace = terminal_zero_boundary_trace_case("inert_x_empty_suffix", x0.clone(), vec![]);
    let one_suffix_trace =
        terminal_zero_boundary_trace_case("inert_x_one_suffix", x0.clone(), vec![Expr::Var(80)]);
    assert_eq!(
        history_trace,
        empty_trace
            .iter()
            .map(|(address, delta)| (format!("LLL{address}"), *delta))
            .collect::<Vec<_>>(),
        "three retained suffix terms only prefix the selected path by LLL"
    );
    assert_eq!(
        one_suffix_trace,
        empty_trace
            .iter()
            .map(|(address, delta)| (format!("L{address}"), *delta))
            .collect::<Vec<_>>(),
        "one retained suffix term only prefixes the selected path by L"
    );
    println!(
        "terminal_zero_boundary_suffix_law\t128_step_paths_and_leaf_deltas_match\tshifts=LLL,L"
    );
    terminal_zero_boundary_trace_case(
        "reducible_payload_one_suffix",
        app(Expr::S, Expr::Var(49)),
        vec![Expr::Var(81)],
    );
}

fn terminal_positive_macro_target(remaining: usize, a: &Expr, x: &Expr, suffix: Vec<Expr>) -> Expr {
    assert!(remaining > 0);
    let t0a = app(tower(0), a.clone());
    let t1a = app(tower(1), a.clone());
    let cell = apply(tower(remaining - 1), [a.clone(), t1a.clone()]);
    let z = app(t0a, cell.clone());
    let v = app(app(x.clone(), t1a), cell.clone());
    let mut args = vec![cell.clone(), app(x.clone(), cell), z, v];
    args.extend(terminal_runtime_record(remaining, a, x));
    args.extend(suffix);
    apply(Expr::S, args)
}

fn terminal_marked_history_record(i: usize) -> Vec<Expr> {
    let t0 = Expr::Var(60);
    let t1 = Expr::Var(61);
    let ti = Expr::Var(60 + i as u8);
    let a = Expr::Var(43);
    let x = Expr::Var(45);
    let t0a = app(t0, a.clone());
    let t1a = app(t1, a.clone());
    let c = app(app(ti, a), t1a.clone());
    let z = app(t0a, c.clone());
    let w = app(app(x.clone(), c.clone()), z.clone());
    let v = app(app(x, t1a), c);
    vec![z, w, v]
}

/// Exact named spine schema suggested by the bounded canonicalized traces.
/// The changing tower levels in history remain concrete; the stable inputs
/// and terminal cell are represented by their canonical markers.
fn terminal_parameter_snapshot_canonical(i: usize) -> Expr {
    let a = Expr::Var(43);
    let x = Expr::Var(45);
    let y = Expr::Var(44);
    let q = Expr::Var(46);
    let cell = Expr::Var(42);
    let t0a = app(tower(0), a.clone());
    let t1a = app(tower(1), a);
    let c0 = app(t0a.clone(), t1a.clone());
    let t1t1a = app(t1a.clone(), t1a.clone());
    let p5 = app(t0a.clone(), t1t1a.clone());
    let prefix = vec![
        c0.clone(),
        app(x.clone(), c0.clone()),
        app(t0a.clone(), c0.clone()),
        app(app(x.clone(), t1a.clone()), c0),
        p5.clone(),
        app(app(x.clone(), t1t1a.clone()), p5),
        app(app(x, t1a), t1t1a),
    ];
    let mut args = prefix;
    for j in 2..i {
        args.extend(terminal_history_record(j));
    }
    let t0x = app(tower(0), Expr::Var(45));
    args.extend([
        y.clone(),
        app(t0x.clone(), cell.clone()),
        app(app(q, cell.clone()), app(t0x, cell.clone())),
        app(app(Expr::Var(45), y), cell),
        tower(0),
        Expr::Var(12),
    ]);
    apply(Expr::S, args)
}

fn instantiate_terminal_markers(term: &Expr, labels: &[(Expr, u8)]) -> Expr {
    if let Expr::Var(index) = term {
        if let Some((value, _)) = labels.iter().find(|(_, marker)| marker == index) {
            return value.clone();
        }
    }
    match term {
        Expr::S | Expr::Var(_) => term.clone(),
        Expr::App(left, right) => app(
            instantiate_terminal_markers(left, labels),
            instantiate_terminal_markers(right, labels),
        ),
    }
}

fn terminal_parameter_snapshot_raw(i: usize) -> Expr {
    let t_i = tower(i);
    let t_i1 = tower(i + 1);
    let t_i2 = tower(i + 2);
    let base = apply(Expr::S, [t_i.clone(), tower(1)]);
    let q = b_iter(2, base.clone());
    let x = app(b(), q.clone());
    let a = app(b(), x.clone());
    let y = app(tower(1), x.clone());
    let cell = apply(app(base.clone(), a.clone()), [y.clone()]);
    let mut labels = vec![
        (cell, 42),
        (a, 43),
        (y, 44),
        (x, 45),
        (q, 46),
        (base, 47),
        (t_i, 48),
        (t_i1, 49),
        (t_i2, 50),
    ];
    labels.sort_by_key(|(term, _)| std::cmp::Reverse(leaves(term)));
    instantiate_terminal_markers(&terminal_parameter_snapshot_canonical(i), &labels)
}

/// Compare a family of distinct tower-seeded inputs after `6+8i` steps.
/// These are parameter-indexed snapshots, not successive states of one run.
fn terminal_parameter_snapshot_probe() {
    let mut reference: Option<Expr> = None;
    let mut canonical_stages = Vec::new();
    for i in 0..=8 {
        let t_i = tower(i);
        let t_i1 = tower(i + 1);
        let t_i2 = tower(i + 2);
        let base = apply(Expr::S, [t_i.clone(), tower(1)]);
        let q = b_iter(2, base.clone());
        let x = app(b(), q.clone());
        let a = app(b(), x.clone());
        let y = app(tower(1), x.clone());
        let cell = apply(app(base.clone(), a.clone()), [y.clone()]);
        let mut state = apply(
            queue_dispatch_term(q.clone(), cell),
            vec![tower(0), Expr::Var(12)],
        );
        for _ in 0..(6 + 8 * i) {
            state = lo_step(&state).expect("stage trace continues");
        }
        let mut labels = vec![
            (app(app(base.clone(), a.clone()), y.clone()), 42),
            (a.clone(), 43),
            (y.clone(), 44),
            (x.clone(), 45),
            (q.clone(), 46),
            (base, 47),
            (t_i, 48),
            (t_i1, 49),
            (t_i2, 50),
        ];
        labels.sort_by_key(|(term, _)| std::cmp::Reverse(leaves(term)));
        let canonical = canonicalize_terminal_stage(&state, &labels);
        if i >= 2 {
            assert_eq!(
                canonical,
                terminal_parameter_snapshot_canonical(i),
                "exact named stage schema at i={i}"
            );
            assert_eq!(
                state,
                terminal_parameter_snapshot_raw(i),
                "raw stage schema at i={i}"
            );
        }
        let same_as_zero = if let Some(expected) = &reference {
            canonical == *expected
        } else {
            reference = Some(canonical.clone());
            true
        };
        if i > 0 {
            assert!(
                !same_as_zero,
                "fixed-state abstraction should fail at i={i}"
            );
        }
        let canonical_spine = spine_argument_leaf_counts(&canonical);
        if i == 2 {
            let args = spine_arguments(&canonical);
            let head = {
                let mut cursor = &canonical;
                while let Expr::App(left, _) = cursor {
                    cursor = left;
                }
                cursor
            };
            println!("terminal_stage_head={}", render_terminal_aliases(head));
            println!(
                "terminal_stage_prefix={:?}",
                args[..7]
                    .iter()
                    .map(|arg| render_terminal_aliases(arg))
                    .collect::<Vec<_>>()
            );
            println!(
                "terminal_stage_suffix={:?}",
                args[args.len() - 6..]
                    .iter()
                    .map(|arg| render_terminal_aliases(arg))
                    .collect::<Vec<_>>()
            );
        }
        canonical_stages.push(canonical.clone());
        println!(
            "terminal_parameter_snapshot\ti={i}\tsteps={}\tsame_as_i0={same_as_zero}\tcanonical_leaves={}\tcanonical_spine_arity={}\tstate_leaves={}",
            6 + 8 * i,
            leaves(&canonical),
            canonical_spine.len(),
            leaves(&state)
        );
    }
    for i in 2..8 {
        let old_args = spine_arguments(&canonical_stages[i]);
        let new_args = spine_arguments(&canonical_stages[i + 1]);
        assert_eq!(old_args.len() + 3, new_args.len(), "history arity at i={i}");
        assert_eq!(&old_args[..7], &new_args[..7], "fixed prefix at i={i}");
        assert_eq!(
            &old_args[old_args.len() - 6..],
            &new_args[new_args.len() - 6..],
            "fixed suffix at i={i}"
        );
        let old_history = &old_args[7..old_args.len() - 6];
        let new_history = &new_args[7..new_args.len() - 6];
        assert_eq!(
            old_history.len() + 3,
            new_history.len(),
            "history block at i={i}"
        );
        assert_eq!(
            &new_history[..old_history.len()],
            old_history,
            "history prefix at i={i}"
        );
        let a = Expr::Var(43);
        let x = Expr::Var(45);
        let y = app(tower(1), a.clone());
        let cell = apply(tower(i), [a.clone(), y.clone()]);
        let z = apply(tower(0), [a.clone(), cell.clone()]);
        let w = apply(x.clone(), [cell.clone(), z.clone()]);
        let v = apply(x, [y, cell]);
        let added_terms: Vec<Expr> = new_history[old_history.len()..]
            .iter()
            .map(|term| (*term).clone())
            .collect();
        assert_eq!(added_terms, [z, w, v], "candidate history records at i={i}");
        if i == 3 || i == 4 {
            let rendered: Vec<String> = added_terms
                .iter()
                .map(|term| pretty_labeled(term, &[], 32))
                .collect();
            println!("terminal_macro_added_history\ti={i}\tterms={rendered:?}");
        }
        let mut candidate_step = terminal_parameter_snapshot_canonical(i);
        for _ in 0..8 {
            candidate_step =
                lo_step(&candidate_step).expect("canonical stage has the predicted next LO step");
        }
        assert_ne!(
            candidate_step,
            terminal_parameter_snapshot_canonical(i + 1),
            "inert-marker canonicalization is not itself an LO transition at i={i}"
        );
        println!("terminal_canonical_snapshots_not_eight_step_lo_related\ti={i}");
        let mut raw_step = terminal_parameter_snapshot_raw(i);
        for _ in 0..8 {
            raw_step = lo_step(&raw_step).expect("raw stage LO trace continues");
        }
        assert_ne!(
            raw_step,
            terminal_parameter_snapshot_raw(i + 1),
            "neighboring parameter-indexed snapshots are not assumed to be an LO transition at i={i}"
        );
        println!("terminal_parameter_snapshots_not_one_eight_step_lo_orbit\ti={i}");
    }
    println!("terminal_parameter_history_delta\tindices=2..8\tfixed_prefix_args=7\tfixed_suffix_args=6\tadded_terms_per_parameter_increment=3");
}

/// Hold the original tower level fixed and inspect successive elapsed
/// eight-step windows. This separates a temporal LO orbit from the
/// parameter-indexed family above.
fn terminal_fixed_seed_runtime_probe() {
    for seed_level in 1..=5 {
        let t_seed = tower(seed_level);
        let t_seed1 = tower(seed_level + 1);
        let t_seed2 = tower(seed_level + 2);
        let base = apply(Expr::S, [t_seed.clone(), tower(1)]);
        let q = b_iter(2, base.clone());
        let x = app(b(), q.clone());
        let a = app(b(), x.clone());
        let y = app(tower(1), x.clone());
        let cell = apply(app(base.clone(), a.clone()), [y.clone()]);
        let start = apply(
            queue_dispatch_term(q.clone(), cell.clone()),
            vec![tower(0), Expr::Var(12)],
        );
        let mut labels = vec![
            (app(app(base.clone(), a.clone()), y.clone()), 42),
            (a.clone(), 43),
            (y.clone(), 44),
            (x.clone(), 45),
            (q.clone(), 46),
            (base, 47),
            (t_seed, 48),
            (t_seed1, 49),
            (t_seed2, 50),
        ];
        labels.sort_by_key(|(term, _)| std::cmp::Reverse(leaves(term)));
        let mut seed_five_suffix: Option<Vec<Expr>> = None;
        for elapsed_stage in 0..=8 {
            let mut stage_labels = labels.clone();
            for tower_level in 0..=seed_level + elapsed_stage + 2 {
                stage_labels.push((tower(tower_level), 60 + tower_level as u8));
            }
            stage_labels.sort_by_key(|(term, _)| std::cmp::Reverse(leaves(term)));
            let mut state = start.clone();
            for _ in 0..(6 + 8 * elapsed_stage) {
                state = lo_step(&state).expect("fixed-seed terminal trace continues");
            }
            let canonical = canonicalize_terminal_stage(&state, &stage_labels);
            if elapsed_stage >= 2 && elapsed_stage <= seed_level {
                let remaining = seed_level - elapsed_stage;
                let runtime_state =
                    terminal_runtime_state(seed_level, remaining, &a, &x, &y, &q, &cell);
                assert_eq!(
                    canonical,
                    canonicalize_terminal_stage(&runtime_state, &stage_labels),
                    "fixed-seed runtime schema at seed={seed_level}, elapsed={elapsed_stage}"
                );
                if remaining > 0 {
                    let mut next = runtime_state;
                    for _ in 0..8 {
                        next = lo_step(&next).expect("positive runtime decrement continues");
                    }
                    assert_eq!(
                        next,
                        terminal_runtime_state(
                            seed_level,
                            remaining - 1,
                            &a,
                            &x,
                            &y,
                            &q,
                            &cell,
                        ),
                        "fixed-seed one-layer LO recurrence at seed={seed_level}, remaining={remaining}"
                    );
                    println!("terminal_fixed_seed_positive_lo_step_verified\tseed={seed_level}\tremaining={remaining}\tsteps=8");
                }
            }
            if seed_level == 5 && elapsed_stage == 0 {
                let args: Vec<String> = spine_arguments(&canonical)
                    .iter()
                    .map(|arg| pretty_labeled(arg, &[], 24))
                    .collect();
                println!("terminal_fixed_seed_after_dispatch_prefix\targs={args:?}");
            }
            if seed_level == 5 && (3..=6).contains(&elapsed_stage) {
                let args = spine_arguments(&canonical);
                let middle = &args[7..args.len() - 6];
                let middle_owned: Vec<Expr> = middle.iter().map(|term| (*term).clone()).collect();
                let expected: Vec<Expr> = if elapsed_stage <= 5 {
                    (7 - elapsed_stage..=4)
                        .flat_map(terminal_marked_history_record)
                        .collect()
                } else {
                    let mut records = terminal_marked_history_record(1);
                    records.remove(0);
                    for level in 2..=4 {
                        records.extend(terminal_marked_history_record(level));
                    }
                    records
                };
                assert_eq!(
                    middle_owned, expected,
                    "fixed-seed record schema at elapsed={elapsed_stage}"
                );
                let suffix: Vec<Expr> = args[args.len() - 6..]
                    .iter()
                    .map(|term| (*term).clone())
                    .collect();
                if elapsed_stage == 3 {
                    seed_five_suffix = Some(suffix);
                } else {
                    assert_eq!(
                        Some(suffix),
                        seed_five_suffix,
                        "fixed trailing suffix at elapsed={elapsed_stage}"
                    );
                }
                println!("terminal_fixed_seed_history_schema_verified\tseed_level=5\telapsed_stage={elapsed_stage}\tmiddle_terms={}", middle.len());
            }
            println!(
            "terminal_fixed_seed_runtime\tseed_level={seed_level}\telapsed_stage={elapsed_stage}\tsteps={}\tspine_arity={}\tspine_arg_leaves={:?}\tcanonical_leaves={}",
            6 + 8 * elapsed_stage,
            spine_arguments(&canonical).len(),
            spine_argument_leaf_counts(&canonical),
            leaves(&canonical)
        );
            if seed_level == 2 && (2..=4).contains(&elapsed_stage) {
                let args = spine_arguments(&canonical);
                let sample: Vec<String> = args
                    .iter()
                    .take(7)
                    .map(|arg| pretty_labeled(arg, &[], 16))
                    .collect();
                println!("terminal_fixed_seed_runtime_prefix\telapsed_stage={elapsed_stage}\targs={sample:?}");
            }
            if seed_level == 5 && (2..=8).contains(&elapsed_stage) {
                let args = spine_arguments(&canonical);
                let prefix: Vec<String> = args
                    .iter()
                    .take(7)
                    .map(|arg| pretty_labeled(arg, &[], 20))
                    .collect();
                println!("terminal_fixed_seed_runtime_control\telapsed_stage={elapsed_stage}\targs={prefix:?}");
                let history: Vec<String> = args[7..args.len() - 6]
                    .iter()
                    .map(|arg| pretty_labeled(arg, &[], 24))
                    .collect();
                println!("terminal_fixed_seed_runtime_middle\telapsed_stage={elapsed_stage}\targs={history:?}");
            }
        }
    }
}

fn terminal_positive_macro_probe() {
    let payloads = [
        ("a_equals_Bx", app(b(), Expr::Var(45)), Expr::Var(45)),
        (
            "nested_B",
            app(b(), app(b(), Expr::Var(45))),
            app(b(), Expr::Var(45)),
        ),
    ];
    let suffixes = [
        Vec::new(),
        vec![Expr::Var(88)],
        vec![tower(0), b()],
        vec![app(Expr::S, Expr::S), tower(1), Expr::Var(89)],
    ];
    let mut cases = 0;
    let base_addresses = ["L", "LLLL", "LLL", "LLLL", "LLL", "LLLLL", "LLLL", "LLLLL"];
    for remaining in 1..=5 {
        for (payload_name, a, x) in &payloads {
            for suffix in &suffixes {
                let suffix = suffix.clone();
                let mut state = terminal_positive_macro_state(remaining, a, x, suffix.clone());
                let mut addresses = Vec::new();
                for step in 0..8 {
                    let (next, address) =
                        lo_step_with_address(&state).expect("terminal positive macro continues");
                    state = next;
                    addresses.push(address);
                    if remaining == 1
                        && *payload_name == "a_equals_Bx"
                        && suffix.is_empty()
                        && step == 4
                    {
                        let t1a = app(tower(1), a.clone());
                        let cell = apply(tower(1), [a.clone(), t1a.clone()]);
                        let prev = app(app(tower(0), a.clone()), t1a.clone());
                        let z = app(app(tower(0), a.clone()), cell.clone());
                        let record_prefix = app(
                            app(t1a, prev.clone()),
                            app(app(x.clone(), app(tower(1), a.clone())), prev),
                        );
                        let expected_after_five = apply(
                            record_prefix,
                            [
                                z.clone(),
                                app(app(x.clone(), cell.clone()), z),
                                app(app(x.clone(), app(tower(1), a.clone())), cell),
                            ],
                        );
                        assert_eq!(
                            state, expected_after_five,
                            "five-step positive macro intermediate"
                        );
                    }
                }
                assert_eq!(
                    state,
                    terminal_positive_macro_target(remaining, a, x, suffix.clone()),
                    "positive terminal macro remaining={remaining}, payload={payload_name}"
                );
                let left_prefix = "L".repeat(suffix.len());
                let expected_addresses: Vec<String> = base_addresses
                    .iter()
                    .map(|address| format!("{left_prefix}{address}"))
                    .collect();
                assert_eq!(
                    addresses, expected_addresses,
                    "positive terminal macro LO addresses remaining={remaining}, payload={payload_name}, suffix={suffix:?}"
                );
                cases += 1;
            }
        }
    }
    println!("terminal_positive_macro_arbitrary_suffix\tcases={cases}\tremaining=1..5\tpayloads=2\taddress_rule=prefix_left_by_suffix_length");
}

/// Generate only the B06 control grammar needed to challenge the redex-depth
/// fingerprint: all application trees with up to four terminal grammar atoms
/// over five fixed atoms. This is not a leaf-frontier search; the outer
/// dispatcher and observation window stay fixed, and each tree is used only
/// as q.
fn control_trees_exactly(leaves: usize) -> Vec<(String, Expr)> {
    let atoms = [
        ("S", Expr::S),
        ("B", b()),
        ("T0", tower(0)),
        ("T1", tower(1)),
        ("v", Expr::Var(11)),
    ];
    if leaves == 1 {
        return atoms
            .into_iter()
            .map(|(name, term)| (name.to_string(), term))
            .collect();
    }

    let mut result = Vec::new();
    for left_leaves in 1..leaves {
        let right_leaves = leaves - left_leaves;
        for (left_name, left) in control_trees_exactly(left_leaves) {
            for (right_name, right) in control_trees_exactly(right_leaves) {
                result.push((
                    format!("({left_name} {right_name})"),
                    app(left.clone(), right),
                ));
            }
        }
    }
    result
}

/// Challenge the root-spine fingerprint with nested and non-S-rooted q terms
/// from a bounded, explicit control grammar, retaining the same suffix and
/// comparing strict-LO address traces after the formal 16-step handoff.
fn zero_cell_control_tree_probe() {
    let suffix = vec![tower(0), Expr::Var(12)];
    let mut controls = Vec::new();
    for leaf_count in 1..=4 {
        controls.extend(
            control_trees_exactly(leaf_count)
                .into_iter()
                .map(|(name, q)| (leaf_count, name, q)),
        );
    }

    let mut reference: Option<Vec<String>> = None;
    let mut min_shared = [16usize; 5];
    let mut counts = [0usize; 5];
    let mut max_leaves = 0usize;
    let mut first_counterexample: Option<(String, usize, String, String)> = None;
    for (control_leaves, name, q) in controls {
        let dispatcher_x = app(b(), q.clone());
        let y = app(tower(1), dispatcher_x.clone());
        let a = app(b(), dispatcher_x.clone());
        let zero_cell = apply(tower(0), [a.clone(), y.clone()]);
        let start = apply(queue_dispatch_term(q.clone(), zero_cell), suffix.clone());
        let component_paths = if name == "B" {
            let mut q_paths = Vec::new();
            let mut x_paths = Vec::new();
            let mut a_paths = Vec::new();
            let mut y_paths = Vec::new();
            collect_subterm_paths(&start, &q, "", &mut q_paths);
            collect_subterm_paths(&start, &dispatcher_x, "", &mut x_paths);
            collect_subterm_paths(&start, &a, "", &mut a_paths);
            collect_subterm_paths(&start, &y, "", &mut y_paths);
            Some((q_paths, x_paths, a_paths, y_paths))
        } else {
            None
        };
        let mut ancestry = if name == "B" {
            let (replayed, tagged) = replay_with_ancestry(&start, 16);
            Some((replayed, tagged))
        } else {
            None
        };
        let mut state = reduce_exactly(start, 16);
        if let Some((replayed, _)) = &ancestry {
            assert_eq!(&state, replayed, "tagged 16-step prefix erases exactly");
        }
        let mut addresses = Vec::with_capacity(16);
        for _ in 0..16 {
            let (next, address) = lo_step_with_address(&state)
                .expect("control-tree path remains reducible in the observation window");
            if name == "B" {
                let (redex_x, redex_y, redex_z) =
                    root_redex_arguments(at_address(&state, &address))
                        .expect("B trace address points to an S redex");
                let labels = [("q", &q), ("X", &dispatcher_x), ("A", &a), ("Y", &y)];
                println!(
                    "queue_zero_control_tree_B_trace_step\tadditional_step={}\taddress={address}\tspine_arity={}\tredex_args={:?}\tredex={}",
                    addresses.len() + 1,
                    spine_arity(&state),
                    (leaves(redex_x), leaves(redex_y), leaves(redex_z)),
                    pretty_labeled(at_address(&state, &address), &labels, 8)
                );
            }
            if (name == "B" || name == "S") && addresses.len() == 15 {
                let redex = at_address(&state, &address);
                let (got_x, got_y, got_z) = root_redex_arguments(redex)
                    .expect("the first split address identifies an S redex");
                let e = app(app(a.clone(), app(b(), a.clone())), y.clone());
                let r = app(app(tower(0), dispatcher_x.clone()), e.clone());
                let is_original_call = (got_x, got_y, got_z) == (&Expr::S, &e, &r);
                if name == "B" {
                    assert!(
                        !is_original_call,
                        "the sampled split is not the original B E R call"
                    );
                    let expected_split_redex =
                        apply(q.clone(), [app(q.clone(), a.clone()), y.clone()]);
                    assert_eq!(redex, &expected_split_redex);
                }
                let labels = [
                    ("q", &q),
                    ("X", &dispatcher_x),
                    ("A", &a),
                    ("Y", &y),
                    ("E", &e),
                    ("R", &r),
                ];
                println!(
                    "queue_zero_control_tree_split_detail\tq={name}\tadditional_step=16\taddress={address}\tselected_redex_is_original_BER_call={is_original_call}\tredex_argument_leaves={:?}\tredex={}\tq_occurrences={}\tA_occurrences={}\tY_occurrences={}\tE_occurrences={}\tR_occurrences={}",
                    (leaves(got_x), leaves(got_y), leaves(got_z)),
                    pretty_labeled(redex, &labels, 10),
                    subterm_occurrences(redex, &q),
                    subterm_occurrences(redex, &a),
                    subterm_occurrences(redex, &y),
                    subterm_occurrences(redex, &e),
                    subterm_occurrences(redex, &r)
                );
                if name == "B" {
                    let (_, tagged_state) = ancestry.as_ref().expect("B ancestry is enabled");
                    let tagged_redex = ancestry_at_address(tagged_state, &address);
                    let mut source_leaves = Vec::new();
                    ancestry_leaf_sources(tagged_redex, &mut source_leaves);
                    assert_eq!(source_leaves.len(), leaves(redex));
                    let (q_paths, x_paths, a_paths, y_paths) = component_paths
                        .as_ref()
                        .expect("B component paths are enabled");
                    let split_labels = [
                        ("q", &q),
                        ("X", &dispatcher_x),
                        ("A", &a),
                        ("Y", &y),
                        ("E", &e),
                        ("R", &r),
                    ];
                    let split_spine = spine_arguments(&state);
                    println!(
                        "queue_zero_control_tree_B_split_spine\tarity={}\targument_leaves={:?}\targuments={:?}",
                        split_spine.len(),
                        split_spine.iter().map(|arg| leaves(arg)).collect::<Vec<_>>(),
                        split_spine
                            .iter()
                            .map(|arg| pretty_labeled(arg, &split_labels, 8))
                            .collect::<Vec<_>>()
                    );
                    let mut origin_counts = HashMap::new();
                    for source in &source_leaves {
                        *origin_counts.entry(source.clone()).or_insert(0usize) += 1;
                    }
                    let mut repeated_origins: Vec<_> = origin_counts
                        .iter()
                        .filter(|(_, count)| **count > 1)
                        .map(|(source, _)| source.clone())
                        .collect();
                    repeated_origins.sort();
                    assert_eq!(source_leaves.len(), 21);
                    assert_eq!(origin_counts.len(), 19);
                    assert_eq!(repeated_origins, ["S@LLRLRRRL", "S@LLRLRRRR"]);
                    let q_origin_count = ancestry_sources_under(&source_leaves, q_paths);
                    let a_origin_count = ancestry_sources_under(&source_leaves, a_paths);
                    let y_origin_count = ancestry_sources_under(&source_leaves, y_paths);
                    assert_eq!(
                        (q_origin_count, a_origin_count, y_origin_count),
                        (20, 8, 11)
                    );
                    let mut used_q_roots = Vec::new();
                    for source in &source_leaves {
                        let (_, path) = source.split_once('@').expect("source tag has an address");
                        if let Some(root) = q_paths
                            .iter()
                            .filter(|root| path.starts_with(root.as_str()))
                            .max_by_key(|root| root.len())
                        {
                            used_q_roots.push(root.clone());
                        }
                    }
                    used_q_roots.sort();
                    used_q_roots.dedup();
                    assert_eq!(used_q_roots.len(), 9);
                    let mut non_q_origins: Vec<_> = source_leaves
                        .iter()
                        .filter(|source| {
                            let (_, path) = source.split_once('@').expect("source tag has address");
                            !q_paths.iter().any(|root| path.starts_with(root))
                        })
                        .cloned()
                        .collect();
                    non_q_origins.sort();
                    non_q_origins.dedup();
                    assert_eq!(non_q_origins, ["S@LLRRLRLL"]);
                    println!(
                        "queue_zero_control_tree_B_split_ancestry\tadditional_step=16\taddress={address}\tselected_redex_leaf_sources={source_leaves:?}"
                    );
                    println!(
                        "queue_zero_control_tree_B_input_component_paths\tq={q_paths:?}\tX={x_paths:?}\tA={a_paths:?}\tY={y_paths:?}"
                    );
                    println!(
                        "queue_zero_control_tree_B_split_source_membership\tredex_leaves={}\tunder_q={}\tunder_X={}\tunder_A={}\tunder_Y={}",
                        source_leaves.len(),
                        q_origin_count,
                        ancestry_sources_under(&source_leaves, x_paths),
                        a_origin_count,
                        y_origin_count,
                    );
                    println!(
                        "queue_zero_control_tree_B_split_used_q_roots\tcount={}\troots={used_q_roots:?}\trepeated_origins={repeated_origins:?}\tnon_q_origins={non_q_origins:?}",
                        used_q_roots.len(),
                    );
                }
            }
            if let Some((_, tagged_state)) = &ancestry {
                let (tagged_next, tagged_address) =
                    ancestry_lo_step(tagged_state).expect("tagged B trace remains reducible");
                assert_eq!(tagged_address, address, "tagged and ordinary redexes agree");
                assert_eq!(
                    ancestry_erase(&tagged_next),
                    next,
                    "tag erasure matches each step"
                );
                ancestry = Some((next.clone(), tagged_next));
            }
            state = next;
            let size = leaves(&state);
            assert!(size <= 250_000, "control-tree leaf cap q={name}");
            max_leaves = max_leaves.max(size);
            addresses.push(address);
        }
        counts[control_leaves] += 1;

        if let Some(base) = &reference {
            let shared = base
                .iter()
                .zip(&addresses)
                .take_while(|(left, right)| left == right)
                .count();
            min_shared[control_leaves] = min_shared[control_leaves].min(shared);
            if shared < 16 && first_counterexample.is_none() {
                first_counterexample = Some((
                    name,
                    shared + 1,
                    base[shared].clone(),
                    addresses[shared].clone(),
                ));
            }
        } else {
            reference = Some(addresses);
        }
    }

    assert_eq!(counts[1..], [5, 25, 250, 3_125]);
    assert_eq!(min_shared[1..], [15, 15, 15, 15]);
    let first = first_counterexample
        .as_ref()
        .expect("the bounded control grammar should expose its first split");
    assert_eq!(first.0, "B");
    assert_eq!(first.1, 16);
    assert_eq!(first.2, "L".repeat(13));
    assert_eq!(first.3, "L".repeat(14));

    let counterexample = first_counterexample
        .map(|(q, step, baseline, observed)| {
            format!("q={q},step={step},baseline={baseline},observed={observed}")
        })
        .unwrap_or_else(|| "none_within_16".to_string());
    for leaf_count in 1..=4 {
        println!(
            "queue_zero_control_tree_family\tcontrol_leaves={leaf_count}\tcases={}\tmin_common_with_first_control={}\tmax_term_leaves={max_leaves}\tleaf_cap=250000",
            counts[leaf_count], min_shared[leaf_count]
        );
    }
    println!(
        "queue_zero_control_tree_summary\tcases={}\tfirst_counterexample={counterexample}\tmax_term_leaves={max_leaves}\tleaf_cap=250000",
        counts.iter().sum::<usize>()
    );
}

fn archive_relay_distinct_payload_probe() {
    let payloads = [("S", Expr::S), ("B", b())];
    let suffixes = [
        ("var", vec![Expr::Var(7)]),
        ("two_vars", vec![Expr::Var(7), Expr::Var(8)]),
        ("frame_var", vec![archive_frame(1), Expr::Var(9)]),
    ];
    let mut paired_cases = 0usize;
    for control in 0..=3 {
        for (suffix_name, suffix) in &suffixes {
            let mut outputs = Vec::new();
            for (payload_name, payload) in &payloads {
                let (steps, next) = if control == 0 {
                    let seed = app(tower(1), payload.clone());
                    let tail = app(
                        app(payload.clone(), app(b(), payload.clone())),
                        seed.clone(),
                    );
                    let next = app(
                        app(seed, tail.clone()),
                        app(app(payload.clone(), app(tower(1), payload.clone())), tail),
                    );
                    (5, next)
                } else {
                    let seed = app(tower(control + 1), payload.clone());
                    let predecessor = app(app(tower(control - 1), payload.clone()), seed.clone());
                    (2, app(app(payload.clone(), seed), predecessor))
                };
                let actual = reduce_exactly(
                    apply(archive_active(control, payload.clone()), suffix.clone()),
                    steps,
                );
                let expected = apply(next, suffix.clone());
                assert_eq!(actual, expected, "control={control} payload={payload_name}");
                for marker in suffix {
                    if let Expr::Var(index) = marker {
                        assert_eq!(occurrences(&actual, *index), 1);
                    }
                }
                outputs.push(actual);
            }
            assert_ne!(
                outputs[0], outputs[1],
                "distinct relayed payloads collapsed at control={control}, suffix={suffix_name}"
            );
            paired_cases += 1;
        }
    }
    println!(
        "archive_relay_distinct_payloads\tpaired_cases={paired_cases}\tpayloads=S,B\tcontrols=zero,positive-1..3\tsuffixes=var,two_vars,frame_var\tzero_steps=5\tpositive_steps=2\tpayload_outputs_distinct=true"
    );
}

/// Continue the retained zero-boundary history endpoint under strict LO.
/// This is deliberately a follow-on probe: previous checks stopped exactly
/// at the four-step `B payload` endpoint.
fn archive_zero_history_follow_on_probe() {
    for (label, payload) in [("S", Expr::S), ("B", b())] {
        let q = app(b(), payload.clone());
        let seed = app(tower(1), q.clone());
        let tail = apply(q.clone(), [app(b(), q.clone()), seed.clone()]);
        let event = apply(q.clone(), [seed.clone(), tail.clone()]);
        let middle = app(app(tower(0), q.clone()), tail.clone());
        let copied_middle = app(app(payload.clone(), tail.clone()), middle.clone());
        let payload_call = apply(payload.clone(), [app(b(), q.clone()), seed.clone()]);
        let fourth_tail = app(
            app(seed.clone(), payload_call.clone()),
            app(app(q.clone(), seed.clone()), payload_call.clone()),
        );
        let expected_fourth = apply(
            fourth_tail,
            [middle.clone(), copied_middle.clone(), event.clone(), Expr::Var(77)],
        );
        let fifth_tail = app(
            app(
                app(app(Expr::S, q.clone()), app(tower(0), q.clone())),
                payload_call.clone(),
            ),
            apply(app(q.clone(), seed.clone()), [payload_call.clone()]),
        );
        let expected_fifth = apply(
            fifth_tail,
            [middle.clone(), copied_middle.clone(), event.clone(), Expr::Var(77)],
        );
        let payload_arg = app(app(tower(0), q.clone()), payload_call.clone());
        let right_call = app(app(q.clone(), seed.clone()), payload_call.clone());
        let eighth_tail = app(
            app(payload_call.clone(), payload_arg.clone()),
            app(app(payload, payload_call.clone()), payload_arg),
        );
        let expected_eighth = apply(
            eighth_tail,
            [
                right_call,
                middle.clone(),
                copied_middle.clone(),
                event.clone(),
                Expr::Var(77),
            ],
        );
        let endpoint = apply(
            app(app(app(tail, middle.clone()), copied_middle.clone()), event.clone()),
            [Expr::Var(77)],
        );
        let marker_start = occurrences(&endpoint, 77);
        let mut current = endpoint;
        let start_leaves = leaves(&current);
        let start_spine = spine_arity(&current);
        let mut addresses = Vec::new();
        let mut max_spine = start_spine;
        let mut max_leaves = start_leaves;
        let mut normal = false;
        for _ in 0..32 {
            let Some((next, address)) = lo_step_with_address(&current) else {
                normal = true;
                break;
            };
            addresses.push(address);
            current = next;
            if addresses.len() == 4 {
                assert_eq!(
                    current, expected_fourth,
                    "the first four strict-LO steps must match the formalized residual for payload={label}"
                );
            }
            if addresses.len() == 5 {
                assert_eq!(
                    current, expected_fifth,
                    "the first five strict-LO steps must match the formalized residual for payload={label}"
                );
            }
            if addresses.len() == 8 {
                assert_eq!(
                    current, expected_eighth,
                    "steps seven and eight must match the formalized payload-call residual for payload={label}"
                );
            }
            max_spine = max_spine.max(spine_arity(&current));
            max_leaves = max_leaves.max(leaves(&current));
        }
        println!(
            "archive_zero_history_follow_on\tpayload={label}\tsteps={}\tnormal={normal}\tall_redexes_below_left={}\tfirst_address={}\tstart_spine={start_spine}\tend_spine={}\tmax_spine={max_spine}\tstart_leaves={start_leaves}\tend_leaves={}\tmax_leaves={max_leaves}\tmarker_start={}\tmarker_end={}",
            addresses.len(),
            addresses.iter().all(|address| address.starts_with('L')),
            addresses.first().map_or("none", String::as_str),
            spine_arity(&current),
            leaves(&current),
            marker_start,
            occurrences(&current, 77),
        );
    }
}

/// Replay the newly formalized positive two-frame re-entry, then inspect its
/// next strict-LO segment. The first 15 steps are asserted against the Lean
/// endpoints; the follow-on trace is exploratory only.
fn archive_positive_reentry_follow_on_probe() {
    for (outer_level, frame_level, next_level) in [(0usize, 1usize, 0usize), (0, 2, 1)] {
        let marker = Expr::Var(77);
        let seed = archive_frame(next_level + 1);
        let payload = archive_payload(0, frame_level, seed.clone());
        let suffix = vec![marker.clone()];
        let mut current = apply(
            archive_active(outer_level + 1, payload.clone()),
            suffix.clone(),
        );

        let step = app(Expr::S, archive_frame(frame_level));
        let tail = apply(
            step.clone(),
            [app(b(), step.clone()), seed.clone()],
        );
        let pending = apply(step.clone(), [seed.clone(), tail.clone()]);
        let copied_tail = apply(app(b(), step), [seed.clone()]);
        let return_seed = app(tower(next_level + 2), tail.clone());
        let return_predecessor = apply(
            tower(next_level),
            [tail.clone(), return_seed.clone()],
        );
        let outer_seed = app(tower(outer_level + 2), payload.clone());
        let outer_predecessor = apply(
            tower(outer_level),
            [payload.clone(), outer_seed.clone()],
        );
        let cycle_history = vec![
            copied_tail,
            return_seed,
            return_predecessor,
            pending,
            outer_seed,
            outer_predecessor,
        ];

        for _ in 0..12 {
            current = lo_step(&current).expect("two-frame handoff continues");
        }
        assert_eq!(
            current,
            apply(
                archive_active(frame_level, seed.clone()),
                cycle_history.iter().cloned().chain(suffix.clone()),
            ),
            "12-step two-frame endpoint disagrees with the Lean theorem",
        );

        let next_payload = app(tower(frame_level + 1), seed.clone());
        let generated = apply(
            tower(frame_level - 1),
            [seed.clone(), next_payload.clone()],
        );
        for _ in 0..3 {
            current = lo_step(&current).expect("positive frame dispatch continues");
        }
        let retained = std::iter::once(generated.clone())
            .chain(cycle_history.iter().cloned())
            .chain(suffix.clone());
        assert_eq!(
            current,
            apply(archive_active(next_level + 1, next_payload.clone()), retained),
            "15-step positive re-entry disagrees with the Lean theorem",
        );

        let start_leaves = leaves(&current);
        let marker_start = occurrences(&current, 77);
        let mut max_leaves = start_leaves;
        let mut addresses = Vec::new();
        let mut snapshots = Vec::new();
        let mut stopped_at_leaf_guard = false;
        for _ in 0..96 {
            let Some((next, address)) = lo_step_with_address(&current) else {
                break;
            };
            current = next;
            addresses.push(address.clone());
            let current_leaves = leaves(&current);
            let current_spine = spine_arity(&current);
            max_leaves = max_leaves.max(current_leaves);
            if [1, 2, 3, 4, 8, 16, 32, 64, 96].contains(&addresses.len()) {
                snapshots.push(format!(
                    "{}:{}:{}:{}",
                    addresses.len(),
                    current_leaves,
                    current_spine,
                    address,
                ));
            }
            if current_leaves > 500_000 {
                stopped_at_leaf_guard = true;
                break;
            }
        }
        println!(
            "archive_positive_reentry_follow_on\tlevels={outer_level},{frame_level},{next_level}\tverified_prefix_steps=15\tfollow_on_steps={}\tleaf_guard_stopped={stopped_at_leaf_guard}\tfirst_follow_on_address={:?}\tstart_leaves={start_leaves}\tmax_leaves={max_leaves}\tend_leaves={}\tmarker_start={marker_start}\tmarker_end={}\tend_spine={}\tsnapshots={}\tend_shape={}",
            addresses.len(),
            addresses.first(),
            leaves(&current),
            occurrences(&current, 77),
            spine_arity(&current),
            snapshots.join(","),
            pretty_labeled(
                &current,
                &[("seed", &seed), ("payload", &next_payload), ("newArg", &generated), ("marker", &marker)],
                7,
            ),
        );
    }
}

/// Explore strict-LO behavior from the raw zero-index/frame payload state,
/// which is adjacent to but not identical with the proved handoff tail state.
fn archive_zero_frame_self_probe() {
    for frame_level in 0usize..=2 {
        let marker = Expr::Var(78);
        let payload = archive_frame(frame_level);
        let seed = app(tower(1), payload.clone());
        let tail = apply(payload.clone(), [app(b(), payload.clone()), seed.clone()]);
        let event = apply(payload.clone(), [seed.clone(), tail.clone()]);
        let expected_zero_iterator = apply(seed.clone(), [tail.clone(), event.clone()]);
        let mut current = apply(archive_active(0, payload.clone()), [marker.clone()]);
        let start_leaves = leaves(&current);
        let mut max_leaves = start_leaves;
        let mut addresses = Vec::new();
        let mut snapshots = Vec::new();
        let mut previous_nested_checkpoint: Option<(usize, Vec<Expr>)> = None;
        let mut leaf_guard_stopped = false;
        let step_cap = if frame_level == 0 { 700 } else { 80 };
        for _ in 0..step_cap {
            let Some((next, address)) = lo_step_with_address(&current) else {
                break;
            };
            current = next;
            addresses.push(address.clone());
            if addresses.len() == 5 {
                assert_eq!(
                    current,
                    apply(expected_zero_iterator.clone(), [marker.clone()]),
                    "the five-step zero iterator must match the Lean endpoint for frame level {frame_level}",
                );
            }
            if addresses.len() == 8 {
                let generated = apply(app(tower(0), payload.clone()), [tail.clone()]);
                let expected_reentry = apply(
                    archive_active(frame_level, tail.clone()),
                    [generated, event.clone(), marker.clone()],
                );
                assert_eq!(
                    current, expected_reentry,
                    "the eight-step zero-frame route must match the Lean re-entry theorem for frame level {frame_level}",
                );
            }
            if addresses.len() == 16 && frame_level == 0 {
                let first_generated =
                    apply(app(tower(0), payload.clone()), [tail.clone()]);
                let second_seed = app(tower(1), tail.clone());
                let second_tail = apply(
                    tail.clone(),
                    [app(b(), tail.clone()), second_seed.clone()],
                );
                let second_event = apply(
                    tail.clone(),
                    [second_seed.clone(), second_tail.clone()],
                );
                let second_generated =
                    apply(app(tower(0), tail.clone()), [second_tail.clone()]);
                let expected_two_rounds = apply(
                    archive_active(0, app(b(), payload.clone())),
                    [
                        seed.clone(),
                        second_tail.clone(),
                        second_generated.clone(),
                        second_event.clone(),
                        first_generated.clone(),
                        event.clone(),
                        marker.clone(),
                    ],
                );
                assert_eq!(
                    current, expected_two_rounds,
                    "the 16-step two-round route must match the Lean theorem for frame level {frame_level}",
                );
            }
            if addresses.len() == 25 && frame_level == 0 {
                let frame = archive_frame(0);
                let b_frame = app(b(), frame.clone());
                let next_seed = app(tower(1), b_frame.clone());
                let next_tail = apply(
                    b_frame.clone(),
                    [app(b(), b_frame.clone()), next_seed.clone()],
                );
                let next_event = apply(
                    b_frame.clone(),
                    [next_seed.clone(), next_tail.clone()],
                );
                let next_generated =
                    apply(app(tower(0), b_frame), [next_tail.clone()]);
                let callback = apply(
                    frame.clone(),
                    [next_tail.clone(), next_generated.clone()],
                );
                let first_generated =
                    apply(app(tower(0), payload.clone()), [tail.clone()]);
                let second_seed = app(tower(1), tail.clone());
                let second_tail = apply(
                    tail.clone(),
                    [app(b(), tail.clone()), second_seed.clone()],
                );
                let second_event = apply(
                    tail.clone(),
                    [second_seed, second_tail.clone()],
                );
                let second_generated =
                    apply(app(tower(0), tail.clone()), [second_tail.clone()]);
                let expected_nine_step_residual = apply(
                    app(app(next_tail, next_generated), callback),
                    [
                        next_event,
                        seed.clone(),
                        second_tail,
                        second_generated,
                        second_event,
                        first_generated,
                        event.clone(),
                        marker.clone(),
                    ],
                );
                assert_eq!(
                    current, expected_nine_step_residual,
                    "the step-25 residual must match the nine-step Lean theorem",
                );
            }
            if addresses.len() == 29 && frame_level == 0 {
                let frame = archive_frame(0);
                let payload = app(b(), frame.clone());
                let next_seed = app(tower(1), payload.clone());
                let next_tail = apply(
                    payload.clone(),
                    [app(b(), payload.clone()), next_seed.clone()],
                );
                let next_event =
                    apply(payload.clone(), [next_seed.clone(), next_tail.clone()]);
                let next_generated =
                    apply(app(tower(0), payload.clone()), [next_tail.clone()]);
                let callback =
                    apply(frame.clone(), [next_tail.clone(), next_generated.clone()]);
                let relay = apply(
                    frame.clone(),
                    [app(b(), payload.clone()), next_seed.clone()],
                );
                let first_generated =
                    apply(app(tower(0), archive_frame(0)), [tail.clone()]);
                let second_seed = app(tower(1), tail.clone());
                let second_tail = apply(
                    tail.clone(),
                    [app(b(), tail.clone()), second_seed.clone()],
                );
                let second_event =
                    apply(tail.clone(), [second_seed, second_tail.clone()]);
                let second_generated =
                    apply(app(tower(0), tail.clone()), [second_tail.clone()]);
                let nested = apply(
                    app(next_seed.clone(), relay.clone()),
                    [apply(app(payload, next_seed), [relay])],
                );
                let expected_thirteen_step_residual = apply(
                    nested,
                    [
                        next_generated,
                        callback,
                        next_event,
                        seed.clone(),
                        second_tail,
                        second_generated,
                        second_event,
                        first_generated,
                        event.clone(),
                        marker.clone(),
                    ],
                );
                assert_eq!(
                    current, expected_thirteen_step_residual,
                    "the step-29 residual must match the thirteen-step Lean theorem",
                );
            }
            if addresses.len() == 33 && frame_level == 0 {
                let frame = archive_frame(0);
                let payload = app(b(), frame.clone());
                let next_seed = app(tower(1), payload.clone());
                let next_tail = apply(
                    payload.clone(),
                    [app(b(), payload.clone()), next_seed.clone()],
                );
                let event_next =
                    apply(payload.clone(), [next_seed.clone(), next_tail.clone()]);
                let generated =
                    apply(app(tower(0), payload.clone()), [next_tail.clone()]);
                let callback =
                    apply(frame.clone(), [next_tail, generated.clone()]);
                let relay = apply(
                    frame.clone(),
                    [app(b(), payload.clone()), next_seed.clone()],
                );
                let dispatch_arg =
                    apply(payload.clone(), [next_seed.clone(), relay.clone()]);
                let next_generated =
                    apply(app(tower(0), payload.clone()), [relay.clone()]);
                let first_generated =
                    apply(app(tower(0), archive_frame(0)), [tail.clone()]);
                let second_seed = app(tower(1), tail.clone());
                let second_tail = apply(
                    tail.clone(),
                    [app(b(), tail.clone()), second_seed.clone()],
                );
                let second_event =
                    apply(tail.clone(), [second_seed, second_tail.clone()]);
                let second_generated =
                    apply(app(tower(0), tail.clone()), [second_tail.clone()]);
                let expected_seventeen_step_residual = apply(
                    app(
                        app(relay.clone(), next_generated.clone()),
                        apply(
                            app(frame, relay),
                            [next_generated],
                        ),
                    ),
                    [
                        dispatch_arg,
                        generated,
                        callback,
                        event_next,
                        seed.clone(),
                        second_tail,
                        second_generated,
                        second_event,
                        first_generated,
                        event.clone(),
                        marker.clone(),
                    ],
                );
                assert_eq!(
                    current, expected_seventeen_step_residual,
                    "the step-33 residual must match the seventeen-step Lean theorem",
                );
            }
            if addresses.len() == 34 && frame_level == 0 {
                let frame = archive_frame(0);
                let payload = app(b(), frame.clone());
                let next_seed = app(tower(1), payload.clone());
                let next_tail = apply(
                    payload.clone(),
                    [app(b(), payload.clone()), next_seed.clone()],
                );
                let event_next =
                    apply(payload.clone(), [next_seed.clone(), next_tail.clone()]);
                let generated =
                    apply(app(tower(0), payload.clone()), [next_tail.clone()]);
                let callback =
                    apply(frame.clone(), [next_tail, generated.clone()]);
                let relay = apply(
                    frame.clone(),
                    [app(b(), payload.clone()), next_seed.clone()],
                );
                let dispatch_arg =
                    apply(payload.clone(), [next_seed.clone(), relay.clone()]);
                let next_generated =
                    apply(app(tower(0), payload.clone()), [relay.clone()]);
                let callback_next = apply(
                    frame,
                    [relay.clone(), next_generated.clone()],
                );
                let first_generated =
                    apply(app(tower(0), archive_frame(0)), [tail.clone()]);
                let second_seed = app(tower(1), tail.clone());
                let second_tail = apply(
                    tail.clone(),
                    [app(b(), tail.clone()), second_seed.clone()],
                );
                let second_event =
                    apply(tail.clone(), [second_seed, second_tail.clone()]);
                let second_generated =
                    apply(app(tower(0), tail.clone()), [second_tail.clone()]);
                let expected_active_reentry = apply(
                    archive_active(0, app(b(), payload)),
                    [
                        next_seed,
                        next_generated,
                        callback_next,
                        dispatch_arg,
                        generated,
                        callback,
                        event_next,
                        seed.clone(),
                        second_tail,
                        second_generated,
                        second_event,
                        first_generated,
                        event.clone(),
                        marker.clone(),
                    ],
                );
                assert_eq!(
                    current, expected_active_reentry,
                    "the step-34 active B-depth increment must match the Lean theorem",
                );
            }
            if frame_level == 0 {
                let current_args = spine_arguments(&current)
                    .into_iter()
                    .cloned()
                    .collect::<Vec<_>>();
                let mut payload_power = archive_frame(0);
                for power in 1..=12 {
                    payload_power = app(b(), payload_power);
                    let target = archive_active(0, payload_power.clone());
                    let target_prefix = spine_arguments(&target)
                        .into_iter()
                        .cloned()
                        .collect::<Vec<_>>();
                    if current_args.starts_with(&target_prefix) {
                        let trailing_args = current_args.len() - target_prefix.len();
                        let expected_step = 4 * power * power + 6 * power + 6;
                        let expected_trailing =
                            (3 * power * power + 5 * power + 6) / 2;
                        assert_eq!(
                            addresses.len(), expected_step,
                            "B-depth checkpoint must match the observed quadratic step formula",
                        );
                        assert_eq!(
                            trailing_args, expected_trailing,
                            "retained suffix length must match the observed quadratic formula",
                        );
                        let current_suffix = current_args[target_prefix.len()..].to_vec();
                        if let Some((previous_power, previous_suffix)) =
                            &previous_nested_checkpoint
                        {
                            assert_eq!(power, *previous_power + 1);
                            assert!(
                                current_suffix.ends_with(previous_suffix),
                                "each new B-depth checkpoint must retain the full previous suffix",
                            );
                            let added_prefix_len =
                                current_suffix.len() - previous_suffix.len();
                            assert_eq!(added_prefix_len, 3 * *previous_power + 4);
                            if *previous_power >= 2 {
                                let frame = archive_frame(0);
                                let current_payload = b_iter(*previous_power, frame.clone());
                                let next_payload = b_iter(power, frame.clone());
                                let current_seed = app(tower(1), current_payload.clone());
                                let initial_relay = apply(
                                    archive_frame(0),
                                    [next_payload.clone(), current_seed.clone()],
                                );
                                let mut expected_prefix = vec![current_seed.clone()];
                                for relay_depth in 0..=*previous_power {
                                    let relay = if relay_depth == 0 {
                                        initial_relay.clone()
                                    } else {
                                        apply(
                                            b_iter(relay_depth, archive_frame(0)),
                                            [next_payload.clone(), current_seed.clone()],
                                        )
                                    };
                                    let generated = app(
                                        app(tower(0), current_payload.clone()),
                                        relay.clone(),
                                    );
                                    let nested_call = apply(
                                        b_iter(
                                            *previous_power - 1,
                                            archive_frame(0),
                                        ),
                                        [relay.clone(), generated.clone()],
                                    );
                                    let seed_call = apply(
                                        current_payload.clone(),
                                        [current_seed.clone(), relay],
                                    );
                                    expected_prefix.extend([generated, nested_call, seed_call]);
                                }
                                if let Some((index, (actual, expected))) = current_suffix
                                    [..added_prefix_len]
                                    .iter()
                                    .zip(expected_prefix.iter())
                                    .enumerate()
                                    .find(|(_, (actual, expected))| actual != expected)
                                {
                                    let labels = [
                                        ("frame0", &frame),
                                        ("payload", &current_payload),
                                        ("next_payload", &next_payload),
                                        ("seed", &current_seed),
                                    ];
                                    eprintln!(
                                        "history block mismatch at index {index}: actual={}, expected={}",
                                        pretty_labeled(actual, &labels, 32),
                                        pretty_labeled(expected, &labels, 32),
                                    );
                                }
                                assert_eq!(
                                    &current_suffix[..added_prefix_len],
                                    expected_prefix.as_slice(),
                                    "new history block must match the indexed B-power pattern",
                                );
                            }
                            println!(
                                "archive_zero_frame_nested_history\tfrom_depth={previous_power}\tto_depth={power}\tadded_prefix_len={added_prefix_len}\tprior_suffix_retained=true"
                            );
                        }
                        println!(
                            "archive_zero_frame_nested_active\tstep={}\tactive_payload=B^{power}(frame0)\ttrailing_args={}",
                            addresses.len(),
                            trailing_args,
                        );
                        previous_nested_checkpoint = Some((power, current_suffix));
                    }
                }
            }
            if frame_level == 0
                && ((17..=27).contains(&addresses.len())
                    || (50..=60).contains(&addresses.len()))
            {
                let base = archive_frame(0);
                let b_frame = app(b(), base.clone());
                let b2_frame = app(b(), b_frame.clone());
                println!(
                    "archive_zero_frame_follow_on\tstep={}\taddress={address}\tleaves={}\tshape={}",
                    addresses.len(),
                    leaves(&current),
                    pretty_labeled(
                        &current,
                        &[
                            ("frame0", &base),
                            ("Bframe0", &b_frame),
                            ("B2frame0", &b2_frame),
                            ("seed0", &seed),
                        ],
                        8,
                    ),
                );
            }
            let current_leaves = leaves(&current);
            max_leaves = max_leaves.max(current_leaves);
            if [
                1, 2, 3, 4, 6, 8, 12, 16, 24, 40, 80, 96, 112, 128, 144, 160,
                176, 186, 200, 250, 300, 350, 400, 450, 466, 500, 556, 600,
            ]
                .contains(&addresses.len())
            {
                snapshots.push(format!(
                    "{}:{}:{}:{}",
                    addresses.len(),
                    current_leaves,
                    spine_arity(&current),
                    address,
                ));
            }
            if current_leaves > 500_000 {
                leaf_guard_stopped = true;
                break;
            }
        }
        let frame_zero_verified_steps =
            if frame_level == 0 { "16,25,29,33,34" } else { "none" };
        println!(
            "archive_zero_frame_self_probe\tframe_level={frame_level}\tverified_steps=5,8\tframe_zero_extra_steps={frame_zero_verified_steps}\ttotal_steps={}\tleaf_guard_stopped={leaf_guard_stopped}\tall_addresses_left={}\tstart_leaves={start_leaves}\tmax_leaves={max_leaves}\tend_leaves={}\tmarker_start=1\tmarker_end={}\tsnapshots={}\tend_shape={}",
            addresses.len(),
            addresses.iter().all(|address| address.starts_with('L')),
            leaves(&current),
            occurrences(&current, 78),
            snapshots.join(","),
            pretty_labeled(&current, &[("payload", &payload), ("marker", &marker)], 7),
        );
    }
}

/// Check whether the active B-power orbit actually enters the proved queue
/// cycle's source configuration at the predicted transition scale.
fn archive_bpower_queue_bridge_probe() {
    let frame = archive_frame(0);
    for depth in 1usize..=4 {
        let payload = b_iter(depth, frame.clone());
        let x = payload.clone();
        let y = app(tower(1), x.clone());
        let cell = apply(x.clone(), [app(b(), x.clone()), y.clone()]);
        let marker = Expr::Var(78);
        let queue_source = apply(
            apply(app(app(Expr::S, Expr::S), x), [y, cell]),
            [marker.clone()],
        );
        let mut current = apply(archive_active(0, payload.clone()), [marker.clone()]);
        let cap = 8 * depth + 10;
        let mut first_match = None;
        let mut matched_state = None;
        for step in 0..=cap {
            if current == queue_source {
                first_match = Some(step);
                matched_state = Some(current.clone());
                break;
            }
            if step == cap {
                break;
            }
            current = lo_step(&current).expect("active B-power state remains reducible");
        }
        let next_payload = b_iter(depth + 1, frame.clone());
        let seed = app(tower(1), payload.clone());
        let mut expected_history = vec![seed.clone()];
        for relay_depth in 0..=depth {
            let relay = if relay_depth == 0 {
                apply(frame.clone(), [next_payload.clone(), seed.clone()])
            } else {
                apply(
                    b_iter(relay_depth, frame.clone()),
                    [next_payload.clone(), seed.clone()],
                )
            };
            let generated = app(app(tower(0), payload.clone()), relay.clone());
            let nested = apply(
                b_iter(depth - 1, frame.clone()),
                [relay.clone(), generated.clone()],
            );
            let seed_call = apply(payload.clone(), [seed.clone(), relay]);
            expected_history.extend([generated, nested, seed_call]);
        }
        let mut single_marker_args = expected_history.clone();
        single_marker_args.push(marker);
        let expected_active = apply(
            archive_active(0, next_payload.clone()),
            single_marker_args,
        );
        for suffix in [vec![Expr::Var(78)], vec![Expr::Var(91), Expr::Var(92)]] {
            let mut expected_args = expected_history.clone();
            expected_args.extend(suffix.clone());
            let expected_active_with_suffix = apply(
                archive_active(0, next_payload.clone()),
                expected_args,
            );
            let mut traced = apply(
                archive_active(0, payload.clone()),
                suffix,
            );
            for _ in 0..cap {
                traced = lo_step(&traced).expect("active B-power transition remains reducible");
            }
            assert_eq!(
                traced, expected_active_with_suffix,
                "generated history block is independent of caller suffix at depth {depth}",
            );
        }
        let queue_endpoint_match = if let Some(mut state) = matched_state {
            let mut found = None;
            for offset in 0..=cap {
                if state == expected_active {
                    found = Some(offset);
                    break;
                }
                if offset == cap {
                    break;
                }
                state = lo_step(&state).expect("queue source remains reducible");
            }
            found
        } else {
            None
        };
        assert_eq!(first_match, Some(3), "active payload enters the queue macro after three LO steps");
        assert_eq!(
            queue_endpoint_match,
            Some(cap - 3),
            "the exact indexed active endpoint occurs three steps before queue re-arm",
        );
        println!(
            "archive_bpower_queue_bridge\tdepth={depth}\tsearch_steps={cap}\tqueue_source_match={first_match:?}\tactive_endpoint_from_queue={queue_endpoint_match:?}\tsuffix_variants=2\tactive_start_leaves={}",
            leaves(&apply(archive_active(0, b_iter(depth, frame.clone())), [Expr::Var(78)])),
        );
    }
}

fn archive_positive_payload_history(m: usize, k: usize, seed: &Expr) -> Vec<Expr> {
    let current = archive_payload(k + 1, m + 1, seed.clone());
    let predecessor = archive_payload(k, m + 1, seed.clone());
    let outer_seed = app(tower(m + 2), current.clone());
    let outer_predecessor = app(app(tower(m), current), outer_seed.clone());
    vec![
        app(seed.clone(), predecessor),
        outer_seed,
        outer_predecessor,
    ]
}

fn archive_two_frame_cycle_history(m: usize, frame_level: usize, next_level: usize) -> Vec<Expr> {
    let seed = archive_frame(next_level + 1);
    let payload = archive_payload(0, frame_level, seed.clone());
    let outer_seed = app(tower(m + 2), payload.clone());
    let outer_predecessor = app(app(tower(m), payload), outer_seed.clone());
    let step = app(Expr::S, archive_frame(frame_level));
    let tail = apply(step.clone(), [app(b(), step.clone()), seed]);
    let pending = apply(step.clone(), [archive_frame(next_level + 1), tail.clone()]);
    let copied_tail = app(app(b(), step), archive_frame(next_level + 1));
    let return_seed = app(tower(next_level + 2), tail.clone());
    let return_predecessor = apply(tower(next_level), [tail, return_seed.clone()]);
    vec![
        copied_tail,
        return_seed,
        return_predecessor,
        pending,
        outer_seed,
        outer_predecessor,
    ]
}

fn archive_tower_stack(levels: &[usize], frame: Expr) -> Expr {
    levels
        .iter()
        .rev()
        .fold(frame, |inner, level| app(tower(*level), inner))
}

fn archive_tower_stack_history(levels: &[usize], frame: &Expr, seed: &Expr) -> Vec<Expr> {
    match levels.split_first() {
        None => Vec::new(),
        Some((level, rest)) => {
            let mut history = archive_tower_stack_history(rest, frame, seed);
            history.push(app(
                app(tower(level - 1), archive_tower_stack(rest, frame.clone())),
                seed.clone(),
            ));
            history
        }
    }
}

fn archive_positive_payload_countdown_history(
    outer_level: usize,
    count: usize,
    seed: &Expr,
) -> Vec<Expr> {
    let mut history = Vec::new();
    for remaining in 0..count {
        history.extend(archive_positive_payload_history(outer_level, remaining, seed));
    }
    history
}

/// Replay the new index-parametric stack-push cycle against its full exact
/// readback list, including arbitrary positive input levels and caller suffix.
fn archive_indexed_tower_stack_push_cycle_probe() {
    let suffix = vec![Expr::Var(97), Expr::Var(98)];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let level_lists = [vec![], vec![1], vec![2, 3]];
    let mut cases = 0usize;
    let mut max_leaves = 0usize;

    for push_level in 2..=4 {
        let m = push_level - 2;
        let active_level = push_level - 1;
        for counter_level in 0..=2 {
            for levels in &level_lists {
                let frame = archive_frame(active_level);
                let base = app(
                    tower(counter_level + 1),
                    app(Expr::S, frame.clone()),
                );
                let seed = archive_tower_stack(levels, base.clone());
                let step = app(Expr::S, frame.clone());
                let b_seed = archive_zero_iterator_tail(&step, &seed);

                let tail_a = archive_zero_iterator_tail(&step, &seed);
                let predecessor_a = archive_payload(counter_level, active_level, tail_a.clone());
                let zero_payload_a = archive_payload(0, active_level, seed.clone());
                let outer_seed_a = app(tower(push_level), zero_payload_a.clone());
                let outer_predecessor_a = app(
                    app(tower(m), zero_payload_a),
                    outer_seed_a.clone(),
                );
                let pending_a = apply(step.clone(), [seed.clone(), tail_a.clone()]);
                let mut history_a = vec![app(tail_a.clone(), predecessor_a)];
                history_a.extend(archive_tower_stack_history(levels, &base, &tail_a));
                history_a.extend([pending_a, outer_seed_a, outer_predecessor_a]);
                history_a.extend(archive_positive_payload_countdown_history(
                    m,
                    counter_level,
                    &seed,
                ));

                let tail_b = archive_zero_iterator_tail(&step, &b_seed);
                let zero_payload_b = archive_payload(0, active_level, b_seed.clone());
                let outer_seed_b = app(tower(push_level), zero_payload_b.clone());
                let outer_predecessor_b = app(
                    app(tower(m), zero_payload_b),
                    outer_seed_b.clone(),
                );
                let pending_b = apply(step.clone(), [b_seed.clone(), tail_b.clone()]);
                let next_seed = app(tower(push_level), seed.clone());
                let next_outer_predecessor = app(
                    app(tower(m), seed.clone()),
                    next_seed.clone(),
                );
                let predecessor_b =
                    archive_payload(counter_level, active_level, next_seed.clone());
                let callback = apply(b(), [step.clone(), seed.clone()]);
                let mut history_b = vec![app(next_seed.clone(), predecessor_b)];
                history_b.extend(archive_tower_stack_history(levels, &base, &next_seed));
                history_b.extend([
                    next_outer_predecessor,
                    callback,
                    tail_b,
                    pending_b,
                    outer_seed_b,
                    outer_predecessor_b,
                ]);
                history_b.extend(archive_positive_payload_countdown_history(
                    m,
                    counter_level,
                    &b_seed,
                ));

                let input = apply(
                    archive_active(
                        active_level,
                        archive_payload(counter_level, active_level, seed.clone()),
                    ),
                    suffix.clone(),
                );
                let mut pushed_levels = vec![push_level];
                pushed_levels.extend(levels.iter().copied());
                let pushed_seed = archive_tower_stack(&pushed_levels, base);
                let generated_history_len = history_b.len() + history_a.len();
                let mut full_history = history_b;
                full_history.extend(history_a);
                full_history.extend(suffix.clone());
                let expected = apply(
                    archive_active(
                        active_level,
                        archive_payload(counter_level, active_level, pushed_seed),
                    ),
                    full_history,
                );
                let steps = 12 * counter_level + 4 * levels.len() + 26;
                assert_eq!(generated_history_len, 11 + 2 * levels.len() + 6 * counter_level);
                assert_eq!(reduce_exactly(input, steps), expected,
                    "indexed stack push level={push_level} counter={counter_level} levels={levels:?}");
                let args = spine_arguments(&expected);
                assert!(args.ends_with(&suffix_refs), "caller suffix order is retained");
                for marker in [97, 98] {
                    assert_eq!(occurrences(&expected, marker), 1);
                }
                max_leaves = max_leaves.max(leaves(&expected));
                cases += 1;
            }
        }
    }
    println!(
        "archive_indexed_tower_stack_push_cycle\tcases={cases}\tpush_levels=2..4\tcounter_levels=0..2\tstack_shapes=3\tmax_leaves={max_leaves}\tmarkers=2"
    );
}

/// Screen whether a source-indexed branch endpoint can re-enter the exact
/// input grammar of the indexed push cycle, under the existing bounded caps.
fn archive_branch_to_indexed_push_reentry_probe() {
    let suffix = vec![Expr::Var(95), Expr::Var(96)];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let stacks = [vec![], vec![1]];
    let mut cases = 0usize;
    let mut hits = 0usize;
    let mut leaf_caps = 0usize;
    let mut max_leaves = 0usize;
    let mut max_steps = 0usize;

    for outer_level in 0..=1 {
        for target in 0..=1 {
            let active_index = target + 1;
            let frame = archive_frame(active_index);
            for levels in &stacks {
                for count_minus_one in 0..=1 {
                    let seed = archive_tower_stack(levels, frame.clone());
                    let input = apply(
                        archive_active(
                            outer_level + 1,
                            archive_payload(count_minus_one + 1, outer_level + 1, seed.clone()),
                        ),
                        suffix.clone(),
                    );
                    let mut pushed_levels = vec![outer_level + 2];
                    pushed_levels.extend(levels.iter().copied());
                    let branch_cost = 6 * count_minus_one + 21 + 4 * levels.len();
                    let mut state = reduce_exactly(input, branch_cost);
                    assert_eq!(
                        archive_active_prefix(&state, 6),
                        Some((active_index, archive_tower_stack(&pushed_levels, frame.clone()))),
                        "source-indexed branch endpoint"
                    );
                    assert!(spine_arguments(&state).ends_with(&suffix_refs));

                    let mut hit = None;
                    let mut scanned = 0usize;
                    for offset in 0..=600 {
                        if offset > 0 {
                            for counter_level in 0..=2 {
                                let base = app(
                                    tower(counter_level + 1),
                                    app(Expr::S, frame.clone()),
                                );
                                let cycle_seed = archive_tower_stack(&pushed_levels, base);
                                let expected_payload =
                                    archive_payload(counter_level, active_index, cycle_seed);
                                if archive_active_prefix(&state, 6)
                                    == Some((active_index, expected_payload))
                                    && spine_arguments(&state).ends_with(&suffix_refs)
                                {
                                    hit = Some((offset, counter_level, leaves(&state)));
                                    break;
                                }
                            }
                            if hit.is_some() {
                                break;
                            }
                        }
                        if offset == 600 || leaves(&state) >= 250_000 {
                            if leaves(&state) >= 250_000 {
                                leaf_caps += 1;
                            }
                            break;
                        }
                        state = lo_step(&state).expect("branch follow-on remains reducible");
                        scanned += 1;
                        assert!(spine_arguments(&state).ends_with(&suffix_refs));
                    }
                    if let Some((offset, counter_level, size)) = hit {
                        println!("archive_branch_to_indexed_push_hit\touter={outer_level}\ttarget={target}\tlevels={levels:?}\tcount_minus_one={count_minus_one}\tsteps_after_branch={offset}\tcycle_counter={counter_level}\tleaves={size}");
                        hits += 1;
                    }
                    max_steps = max_steps.max(scanned);
                    max_leaves = max_leaves.max(leaves(&state));
                    for marker in [95, 96] {
                        assert_eq!(occurrences(&state, marker), 1);
                    }
                    cases += 1;
                }
            }
        }
    }
    println!("archive_branch_to_indexed_push_summary\tcases={cases}\thits={hits}\tstep_cap=600\tleaf_cap=250000\tleaf_caps={leaf_caps}\tmax_steps={max_steps}\tmax_leaves={max_leaves}\tmarkers=2");
}

fn archive_zero_iterator_tail(step: &Expr, seed: &Expr) -> Expr {
    app(app(step.clone(), app(b(), step.clone())), seed.clone())
}

fn archive_counter_stack_phase_probe() {
    let suffix = vec![Expr::Var(91), Expr::Var(92)];
    let mut positive_steps = 0usize;
    let mut a_zero_boundaries = 0usize;
    let mut b_zero_boundaries = 0usize;
    let mut full_cycles = 0usize;

    for reset_level in 0..=3 {
        for levels in [vec![3usize], vec![1usize, 2]] {
            let frame = archive_frame(2);
            let base = app(tower(reset_level + 1), app(Expr::S, frame.clone()));
            let seed = archive_tower_stack(&levels, base.clone());
            let step = app(Expr::S, frame.clone());
            let b_seed = archive_zero_iterator_tail(&step, &seed);

            for counter in 1..=3 {
                for (phase_seed, label) in [(&seed, "A"), (&b_seed, "B")] {
                    let input = apply(
                        archive_active(2, archive_payload(counter, 2, phase_seed.clone())),
                        suffix.clone(),
                    );
                    let mut args = archive_positive_payload_history(1, counter - 1, phase_seed);
                    args.extend(suffix.clone());
                    let expected = apply(
                        archive_active(2, archive_payload(counter - 1, 2, phase_seed.clone())),
                        args,
                    );
                    assert_eq!(reduce_exactly(input, 6), expected,
                        "phase-{label} decrement reset={reset_level} count={counter}");
                    positive_steps += 1;
                }
            }

            let tail = archive_zero_iterator_tail(&step, &seed);
            let zero_payload = archive_payload(0, 2, seed.clone());
            let outer_seed = app(tower(3), zero_payload);
            let outer_predecessor = app(
                app(tower(1), archive_payload(0, 2, seed.clone())), outer_seed.clone());
            let pending = app(app(step.clone(), seed.clone()), tail.clone());
            let predecessor = archive_payload(reset_level, 2, tail.clone());
            let mut a_history = vec![app(tail.clone(), predecessor.clone())];
            a_history.extend(archive_tower_stack_history(&levels, &base, &tail));
            a_history.extend([pending, outer_seed, outer_predecessor]);
            a_history.extend(suffix.clone());
            let a_input = apply(
                archive_active(2, archive_payload(0, 2, seed.clone())), suffix.clone());
            let a_expected = apply(archive_active(2, predecessor), a_history);
            assert_eq!(reduce_exactly(a_input, 2 * levels.len() + 11), a_expected,
                "A zero boundary reset={reset_level} levels={levels:?}");
            a_zero_boundaries += 1;

            let tail_b = archive_zero_iterator_tail(&step, &b_seed);
            let zero_payload_b = archive_payload(0, 2, b_seed.clone());
            let outer_seed_b = app(tower(3), zero_payload_b.clone());
            let outer_predecessor_b = app(
                app(tower(1), zero_payload_b), outer_seed_b.clone());
            let pending_b = app(app(step.clone(), b_seed.clone()), tail_b.clone());
            let next_seed = app(tower(3), seed.clone());
            let next_outer_predecessor = app(app(tower(1), seed.clone()), next_seed.clone());
            let next_predecessor = archive_payload(reset_level, 2, next_seed.clone());
            let callback = app(app(b(), step.clone()), seed.clone());
            let mut b_history = vec![app(next_seed, next_predecessor.clone())];
            b_history.extend(archive_tower_stack_history(&levels, &base, &app(tower(3), seed.clone())));
            b_history.extend([
                next_outer_predecessor, callback, tail_b, pending_b,
                outer_seed_b, outer_predecessor_b,
            ]);
            b_history.extend(suffix.clone());
            let b_input = apply(
                archive_active(2, archive_payload(0, 2, b_seed)), suffix.clone());
            let mut pushed_levels = vec![3usize];
            pushed_levels.extend(levels.iter().copied());
            let b_expected = apply(archive_active(2, archive_payload(reset_level, 2,
                archive_tower_stack(&pushed_levels, base.clone()))), b_history);
            assert_eq!(reduce_exactly(b_input, 2 * levels.len() + 15), b_expected,
                "B zero boundary reset={reset_level} levels={levels:?}");
            b_zero_boundaries += 1;

            for counter in 0..=3 {
                let initial = apply(
                    archive_active(2, archive_payload(counter, 2, seed.clone())),
                    suffix.clone());
                let steps = 6 * counter + 6 * reset_level + 4 * levels.len() + 26;
                let endpoint = reduce_exactly(initial, steps);
                let (index, payload) = archive_active_prefix(&endpoint, 8)
                    .expect("two-phase mode cycle returns to active A state");
                assert_eq!(index, 2);
                assert_eq!(payload, archive_payload(reset_level, 2,
                    archive_tower_stack(&pushed_levels, base.clone())));
                for marker in [91, 92] {
                    assert_eq!(occurrences(&endpoint, marker), 1);
                }
                full_cycles += 1;
            }
        }
    }

    println!("archive_two_phase_state_machine\tpositive_decrements={positive_steps}\tA_zero_boundaries={a_zero_boundaries}\tB_zero_boundaries={b_zero_boundaries}\tfull_cycles={full_cycles}\tmarkers=2");
}

fn archive_counter_stack_invocation_probe() {
    let suffix = vec![Expr::Var(91), Expr::Var(92)];
    let frame = archive_frame(2);
    let mut checked = 0usize;
    let mut cases = vec![(0usize, 0usize, 0usize, "zero")];
    for counter in 0..=3 {
        cases.push((counter + 1, counter, counter + 1, "positive"));
    }
    for (selector, counter, reset_level, label) in cases {
        let base = app(tower(reset_level + 1), app(Expr::S, frame.clone()));
        let levels = if selector == 0 { vec![3usize] } else { Vec::new() };
        let seed = archive_tower_stack(&levels, base);
        let expected_payload = archive_payload(counter, 2, seed);
        let mut state = apply(archive_invoke(selector, frame.clone()), suffix.clone());
        let mut found = None;
        for offset in 0..=256 {
            if archive_active_prefix(&state, 2)
                .is_some_and(|(index, payload)| index == 2 && payload == expected_payload)
            {
                found = Some(offset);
                break;
            }
            if offset == 256 {
                break;
            }
            state = lo_step(&state).expect("invocation branch remains reducible to state entry");
        }
        let offset = found.expect("invocation reaches the shared counter/stack grammar");
        if label == "positive" {
            assert_eq!(offset, 5, "positive state entry follows its exact Lean macro");
        } else {
            assert_eq!(offset, 25, "zero state entry follows its exact Lean macro");
        }
        for marker in [91, 92] {
            assert_eq!(occurrences(&state, marker), 1, "{label} state entry preserves marker");
        }
        let suffix_refs = suffix.iter().collect::<Vec<_>>();
        assert!(spine_arguments(&state).ends_with(&suffix_refs));
        if label == "positive" {
            let cycle_cost = 12 * counter + 32;
            let mut endpoint = state.clone();
            for _ in 0..cycle_cost {
                endpoint = lo_step(&endpoint)
                    .expect("selector-initialized state completes its reset cycle");
            }
            let final_base = app(
                tower(reset_level + 1),
                app(Expr::S, frame.clone()),
            );
            let final_payload = archive_payload(
                reset_level,
                2,
                archive_tower_stack(&[3], final_base),
            );
            assert!(archive_active_prefix(&endpoint, 2)
                .is_some_and(|(index, payload)| index == 2 && payload == final_payload),
                "positive selector reaches its incremented counter and pushed stack");
            assert_eq!(offset + cycle_cost, 12 * counter + 37);
            for marker in [91, 92] {
                assert_eq!(occurrences(&endpoint, marker), 1,
                    "positive reset cycle preserves marker");
            }
            assert!(spine_arguments(&endpoint).ends_with(&suffix_refs));
            println!(
                "archive_counter_stack_increment\tinput={selector}\tsteps={}\tendpoint_counter={reset_level}\tstack=[3]\tmarkers=2",
                offset + cycle_cost,
            );
        }
        checked += 1;
        println!("archive_counter_stack_entry\tbranch={label}\tsteps={offset}\tmarkers=2");
    }
    assert_eq!(checked, 5);
}

fn archive_counter_stack_relevel_scan_probe() {
    let marker = Expr::Var(95);
    let suffix = vec![Expr::Var(96), marker.clone()];
    let frame = archive_frame(2);
    let mut state = apply(archive_invoke(1, frame.clone()), suffix);
    for _ in 0..37 {
        state = lo_step(&state)
            .expect("selector-one invocation and increment cycle remain reducible");
    }
    let original_reset_base = app(tower(2), app(Expr::S, frame.clone()));
    let original_reset_state = archive_active(
        2,
        archive_payload(1, 2, archive_tower_stack(&[3], original_reset_base)),
    );
    assert!(has_active_prefix_with_marker(
        &state,
        &original_reset_state,
        &marker,
    ));

    let mut candidates = Vec::new();
    for reset_level in 0..=4 {
        if reset_level == 1 {
            continue;
        }
        let base = app(tower(reset_level + 1), app(Expr::S, frame.clone()));
        let step = app(Expr::S, frame.clone());
        for levels in [vec![], vec![3usize], vec![1usize, 2]] {
            let seed = archive_tower_stack(&levels, base.clone());
            let b_seed = archive_zero_iterator_tail(&step, &seed);
            for counter in 0..=4 {
                for (phase, phase_seed) in [
                    ("A", seed.clone()),
                    ("B", b_seed.clone()),
                ] {
                    candidates.push((
                        format!("reset={reset_level},count={counter},levels={levels:?},phase={phase}"),
                        archive_active(2, archive_payload(counter, 2, phase_seed)),
                    ));
                }
            }
        }
    }
    let mut hit = None;
    let mut scanned = 0usize;
    let mut leaf_cap_hit = false;
    for offset in 0..=600 {
        if let Some((label, _)) = candidates
            .iter()
            .find(|(_, candidate)| has_active_prefix_with_marker(&state, candidate, &marker))
        {
            hit = Some((offset, label.clone()));
            break;
        }
        if offset == 600 {
            break;
        }
        state = lo_step(&state).expect("post-increment term remains reducible");
        scanned += 1;
        assert_eq!(occurrences(&state, 95), 1, "relevel scan retained marker");
        if leaves(&state) >= 250_000 {
            leaf_cap_hit = true;
            break;
        }
    }
    if let Some((offset, label)) = hit {
        println!("archive_counter_stack_relevel_hit\tsteps_after_increment={offset}\t{label}\tcandidates={}", candidates.len());
    } else {
        println!("archive_counter_stack_relevel_no_hit\tsteps_scanned={scanned}\tcandidates={}\tleaf_cap_hit={leaf_cap_hit}\tleaves={}\tmarker=retained", candidates.len(), leaves(&state));
    }
}

/// Probe the next two selector-driven increments for a native LO re-entry to
/// the exact next-selector active state. This is bounded guidance only.
fn archive_counter_stack_repeat_entry_scan_probe() {
    let marker = Expr::Var(99);
    let suffix = vec![Expr::Var(98), marker.clone()];
    let frame = archive_frame(2);

    for counter in 1..=2 {
        let selector = counter + 1;
        let mut state = apply(archive_invoke(selector, frame.clone()), suffix.clone());
        let entry_steps = 5;
        state = reduce_exactly(state, entry_steps);
        let cycle_steps = 12 * counter + 32;
        state = reduce_exactly(state, cycle_steps);

        let current_base = app(tower(counter + 2), app(Expr::S, frame.clone()));
        let current = archive_active(
            2,
            archive_payload(
                counter + 1,
                2,
                archive_tower_stack(&[3], current_base),
            ),
        );
        assert!(has_active_prefix_with_marker(&state, &current, &marker));

        let next_base = app(tower(counter + 3), app(Expr::S, frame.clone()));
        let next_entry = archive_active(
            2,
            archive_payload(counter + 1, 2, next_base),
        );
        let next_entry_seed = app(
            tower(counter + 3),
            app(Expr::S, frame.clone()),
        );
        let next_entry_payload = app(
            app(tower(counter + 1), app(Expr::S, frame.clone())),
            next_entry_seed.clone(),
        );
        let next_entry_callback = app(next_entry_seed, next_entry_payload);
        let next_entry_args = spine_arguments(&next_entry);
        let source_args = spine_arguments(&state);
        assert!(source_args.len() >= next_entry_args.len());
        let suffix = source_args[next_entry_args.len()..]
            .iter()
            .map(|term| (*term).clone())
            .collect::<Vec<_>>();
        let mut fresh_entry_target = next_entry.clone();
        fresh_entry_target = app(fresh_entry_target, next_entry_callback.clone());
        for argument in &suffix {
            fresh_entry_target = app(fresh_entry_target, argument.clone());
        }
        assert_eq!(
            leaves(&fresh_entry_target),
            leaves(&state) + 77 + 6 * counter,
            "fresh callback target has the proved exact leaf gap",
        );
        let source_payload = archive_payload(
            counter + 1,
            2,
            archive_tower_stack(&[3], app(tower(counter + 2), app(Expr::S, frame.clone()))),
        );
        let after_first = lo_step(&state).expect("increment endpoint remains reducible");
        assert_ne!(
            spine_arguments(&after_first).len(),
            spine_arguments(&fresh_entry_target).len(),
            "one-step state cannot equal fresh callback target by spine arity",
        );
        let after_second = lo_step(&after_first).expect("second forced LO step exists");
        assert_eq!(
            leaves(&after_second),
            leaves(&state) + 2 * leaves(&source_payload) + 9,
            "the first two forced steps have exact proved leaf gain",
        );
        assert!(
            leaves(&after_second) > leaves(&fresh_entry_target),
            "the source overshoots callback target after two forced steps",
        );
        let mut active_core_hit = None;
        let mut fresh_history_hit = None;
        let mut scanned = 0usize;
        let mut leaf_cap_hit = false;
        for offset in 0..=600 {
            if active_core_hit.is_none()
                && has_active_prefix_with_marker(&state, &next_entry, &marker)
            {
                active_core_hit = Some(offset);
            }
            let state_args = spine_arguments(&state);
            let fresh_history_match = state_args.len() > next_entry_args.len() + 1
                && state_args[..next_entry_args.len()] == next_entry_args[..]
                && state_args[next_entry_args.len()] == &next_entry_callback
                && state_args.last() == Some(&&marker);
            if fresh_history_hit.is_none() && fresh_history_match {
                fresh_history_hit = Some(offset);
            }
            if active_core_hit.is_some() && fresh_history_hit.is_some() {
                break;
            }
            if offset == 600 {
                break;
            }
            state = lo_step(&state).expect("post-increment LO path remains reducible");
            scanned += 1;
            assert_eq!(occurrences(&state, 99), 1, "repeat-entry scan retains marker");
            if leaves(&state) >= 250_000 {
                leaf_cap_hit = true;
                break;
            }
        }
        println!(
            "archive_counter_stack_repeat_entry_scan\tselector={selector}\tsteps_scanned={scanned}\tactive_core_hit={active_core_hit:?}\tfresh_callback_hit={fresh_history_hit:?}\tleaf_cap_hit={leaf_cap_hit}\tleaves={}\tmarker=retained",
            leaves(&state),
        );
    }
}

/// Test whether a positive tower stack layer can act as a countdown whose
/// zero continuation is the remaining stack. This is a distinct pop route:
/// the payload count is the top level and its seed is the tail stack.
fn archive_counter_stack_pop_probe() {
    let marker = Expr::Var(97);
    let suffix = vec![Expr::Var(98), marker.clone()];
    let frame = archive_frame(2);
    let mut cases = 0usize;
    let mut max_leaves = 0usize;
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    for reset in 0..=3 {
        let base = app(tower(reset + 1), app(Expr::S, frame.clone()));
        for levels in [
            vec![1usize], vec![2usize], vec![3usize], vec![4usize],
            vec![3usize, 1], vec![3usize, 2], vec![3usize, 3],
        ] {
            let Some((&top, rest)) = levels.split_first() else { unreachable!() };
            let residual_stack = archive_tower_stack(rest, base.clone());
            let mut state = apply(
                archive_active(2, archive_payload(top, 2, residual_stack.clone())),
                suffix.clone(),
            );
            let expected_steps = 6 * top + 6 * reset + 2 * rest.len() + 20;
            let mut endpoint = None;
            for offset in 0..=expected_steps {
                if let Some((index, payload)) = archive_active_prefix(&state, 2) {
                    if index == 2
                        && payload == residual_stack
                        && spine_arguments(&state).ends_with(&suffix_refs)
                    {
                        endpoint = Some(offset);
                        break;
                    }
                }
                if offset < expected_steps {
                    state = lo_step(&state).expect("stack-pop route remains reducible");
                    assert_eq!(occurrences(&state, 97), 1, "stack-pop route retains marker");
                }
            }
            assert_eq!(endpoint, Some(expected_steps), "exact residual-stack endpoint");
            assert_eq!(occurrences(&state, 97), 1, "stack-pop endpoint retains marker");
            max_leaves = max_leaves.max(leaves(&state));
            cases += 1;
        }
    }
    assert_eq!(cases, 28);
    println!("archive_counter_stack_pop_summary\tcases={cases}\tformula=6*head+6*reset+2*tail_len+20\tmax_leaves={max_leaves}\tmarkers=retained");
}

/// After the exact counter-stack pop exposes the remaining positive tower
/// stack, test whether native LO reformats its next layer as a payload counter
/// over the remaining tail. This is a bounded candidate screen only.
fn archive_counter_stack_pop_next_head_probe() {
    let marker = Expr::Var(107);
    let suffix = vec![Expr::Var(108), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let frame = archive_frame(2);
    let mut cases = 0usize;
    let mut hits = 0usize;
    let mut max_leaves = 0usize;
    let mut max_steps = 0usize;
    let mut capped = 0usize;
    for reset in 0..=1 {
        let base = app(tower(reset + 1), app(Expr::S, frame.clone()));
        for next_head in 1..=3 {
            for tail in [vec![], vec![1usize]] {
                let rest = std::iter::once(next_head)
                    .chain(tail.iter().copied())
                    .collect::<Vec<_>>();
                let residual_stack = archive_tower_stack(&rest, base.clone());
                let mut state = apply(
                    archive_active(2, archive_payload(1, 2, residual_stack.clone())),
                    suffix.clone(),
                );
                let pop_steps = 6 + 6 * reset + 2 * rest.len() + 20;
                for _ in 0..pop_steps {
                    state = lo_step(&state).expect("pop prefix remains reducible");
                    assert_eq!(occurrences(&state, 107), 1, "pop prefix retains marker");
                }
                assert_eq!(
                    archive_active_prefix(&state, 2)
                        .map(|(index, payload)| (index, payload.clone())),
                    Some((2, residual_stack.clone())),
                    "probe begins at the exact stack-pop endpoint",
                );

                let next_seed = archive_tower_stack(&tail, base.clone());
                let next_payload = archive_payload(next_head, 2, next_seed);
                let core_len = spine_arguments(&archive_active(2, residual_stack.clone())).len();
                let pop_arguments = spine_arguments(&state)
                    .into_iter()
                    .cloned()
                    .collect::<Vec<_>>();
                let pop_suffix = pop_arguments[core_len..].to_vec();
                let source_leaves = leaves(&state);
                let target_leaves = leaves(&apply(
                    archive_active(2, next_payload.clone()),
                    pop_suffix.clone(),
                ));
                let target = apply(archive_active(2, next_payload.clone()), pop_suffix);
                let source_first = lo_step_with_address(&state);
                let target_first = lo_step_with_address(&target);
                let source_next_address = source_first
                    .as_ref()
                    .map(|(_, address)| if address.is_empty() { "root".to_string() } else { address.clone() });
                let target_next_address = target_first
                    .as_ref()
                    .map(|(_, address)| if address.is_empty() { "root".to_string() } else { address.clone() });
                let source_next_leaves = source_first.as_ref().map(|(term, _)| leaves(term));
                let target_next_leaves = target_first.as_ref().map(|(term, _)| leaves(term));
                let redex_profile = |term: &Expr, first: &Option<(Expr, String)>| {
                    first.as_ref().and_then(|(_, address)| {
                        redex_arguments_at(term, address).map(|(x, y, z)| {
                            (leaves(x), leaves(y), leaves(z))
                        })
                    })
                };
                let source_redex_profile = redex_profile(&state, &source_first);
                let target_redex_profile = redex_profile(&target, &target_first);
                let same_first_address = source_next_address == target_next_address;
                let expected_first_address = "L".repeat(16 + 3 * reset + tail.len());
                let post1_leaf_gap = source_next_leaves
                    .zip(target_next_leaves)
                    .map(|(source, target)| target - source);
                assert!(same_first_address, "first LO redex address agrees");
                assert_eq!(
                    source_next_address.as_deref(),
                    Some(expected_first_address.as_str()),
                    "first LO address depends only on reset depth and tail length",
                );
                assert_eq!(
                    target_next_address.as_deref(),
                    Some(expected_first_address.as_str()),
                    "target first LO address matches the source spine position",
                );
                assert_eq!(post1_leaf_gap, Some(66), "first-step gap update");
                assert_eq!(
                    source_redex_profile.map(|(x, y, _)| (x, y)),
                    target_redex_profile.map(|(x, y, _)| (x, y)),
                    "first redex x/y argument leaf counts agree",
                );
                assert_eq!(
                    target_redex_profile.map(|(_, _, z)| z)
                        .zip(source_redex_profile.map(|(_, _, z)| z))
                        .map(|(target, source)| target - source),
                    Some(22),
                    "target first redex z argument is 22 leaves larger",
                );
                let expected_source_z = 34 + 2 * next_head + 2 * reset + 7 * tail.len();
                assert_eq!(
                    source_redex_profile.map(|(_, _, z)| z),
                    Some(expected_source_z),
                    "source first-redex z leaf formula on the bounded grid",
                );
                assert_eq!(
                    target_leaves,
                    source_leaves + 44,
                    "same-history next-head payload has the exact 44-leaf gain",
                );
                let source_after_first =
                    lo_step(&state).expect("post-pop first LO contraction");
                let source_after_second =
                    lo_step(&source_after_first).expect("post-pop second LO contraction");
                assert_eq!(
                    leaves(&source_after_second),
                    source_leaves + 2 * leaves(&residual_stack) + 9,
                    "two forced LO contractions have the exact leaf gain",
                );
                assert!(
                    leaves(&source_after_second) > target_leaves,
                    "the same-suffix next-head target is already overshot after two LO steps",
                );
                let mut hit = None;
                let mut scanned = 0usize;
                for offset in 0..=600 {
                    if let Some((index, payload)) = archive_active_prefix(&state, 2) {
                        if index == 2
                            && payload == next_payload
                            && spine_arguments(&state).ends_with(&suffix_refs)
                        {
                            hit = Some(offset);
                            break;
                        }
                    }
                    if offset == 600 || leaves(&state) >= 250_000 {
                        if leaves(&state) >= 250_000 {
                            capped += 1;
                        }
                        break;
                    }
                    state = lo_step(&state).expect("post-pop LO trace remains reducible");
                    scanned += 1;
                    assert_eq!(occurrences(&state, 107), 1, "post-pop trace retains marker");
                }
                if hit.is_some() {
                    hits += 1;
                }
                max_steps = max_steps.max(scanned);
                max_leaves = max_leaves.max(leaves(&state));
                println!(
                    "archive_counter_stack_pop_next_head\treset={reset}\tnext={next_head}\ttail={tail:?}\tsteps={scanned}\thit={hit:?}\tsource_leaves={source_leaves}\ttarget_leaves={target_leaves}\tsame_first_address={same_first_address}\tpost1_leaf_gap={post1_leaf_gap:?}\tsource_first={source_next_address:?}\ttarget_first={target_next_address:?}\tsource_redex={source_redex_profile:?}\ttarget_redex={target_redex_profile:?}\tsource_after1={source_next_leaves:?}\ttarget_after1={target_next_leaves:?}\tleaves={}\tmarker=retained",
                    leaves(&state),
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 12);
    println!("archive_counter_stack_pop_next_head_summary\tcases={cases}\thits={hits}\tmax_steps={max_steps}\tmax_leaves={max_leaves}\tleaf_caps={capped}\tmarkers=retained");
}

/// Test whether a nonempty stack stored under a target frame survives the
/// one-to-zero payload branch as an exact mixed-control stack-growth state.
fn archive_counter_stack_targeted_branch_probe() {
    let marker = Expr::Var(99);
    let suffix = vec![Expr::Var(100), marker.clone()];
    let mut stack_shapes = vec![Vec::new()];
    for first in 0..=4 {
        stack_shapes.push(vec![first]);
        for second in 0..=4 {
            stack_shapes.push(vec![first, second]);
            for third in 0..=4 {
                stack_shapes.push(vec![first, second, third]);
            }
        }
    }
    let tails = [
        vec![], vec![1], vec![2], vec![3], vec![4],
        vec![1, 2], vec![3, 1], vec![3, 2],
        vec![0], vec![0, 1], vec![1, 0], vec![3, 0], vec![0, 3], vec![1, 0, 2],
    ];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut cases = 0usize;
    let mut hits = 0usize;
    let mut capped = 0usize;
    let mut max_leaves = 0usize;
    for target in 0..=3 {
        let frame = archive_frame(target + 1);
        for tail in &tails {
            let seed = archive_tower_stack(&tail, frame.clone());
            let mut state = apply(
                archive_active(2, archive_payload(1, 2, seed)),
                suffix.clone(),
            );
            let mut hit = None;
            for offset in 0..=800 {
                if target == 1 && tail.as_slice() == [0] && (12..=21).contains(&offset) {
                    println!(
                        "archive_counter_stack_first_zero_trace\toffset={offset}\tspine={}\thead={}",
                        bounded_spine_operand_signature(&state),
                        first_argument_spine_signature(&state, 8),
                    );
                }
                if offset > 0 {
                    if let Some((index, payload)) = archive_active_prefix(&state, 5) {
                        if index == target + 1
                            && stack_shapes.iter().any(|levels| {
                                payload == archive_tower_stack(
                                    levels,
                                    archive_frame(target + 1),
                                )
                            })
                            && spine_arguments(&state).ends_with(&suffix_refs)
                        {
                            let levels = stack_shapes.iter().find(|levels| {
                                payload == archive_tower_stack(
                                    levels,
                                    archive_frame(target + 1),
                                )
                            }).cloned().unwrap();
                            hit = Some((offset, levels, leaves(&state)));
                            break;
                        }
                    }
                }
                if offset == 800 || leaves(&state) >= 250_000 {
                    if leaves(&state) >= 250_000 { capped += 1; }
                    break;
                }
                state = lo_step(&state).expect("targeted branch remains reducible");
                assert_eq!(occurrences(&state, 99), 1, "targeted branch retains marker");
            }
            if hit.is_none() {
                if let Some((index, payload)) = archive_active_prefix(&state, 8) {
                    let counter = (0..=4).find(|count| {
                        payload == archive_payload(
                            *count,
                            index,
                            archive_frame(target + 1),
                        )
                    });
                    println!("archive_counter_stack_targeted_branch_unclassified\ttarget={target}\ttail={tail:?}\tactive_index={index}\tpayload_spine_args={}\tcounter_match={counter:?}\tleaves={}", spine_arguments(&payload).len(), leaves(&state));
                } else {
                    let root_args = spine_arguments(&state);
                    let head_signature = first_argument_spine_signature(&state, 6);
                    let argument_shape = root_args.iter().take(8)
                        .map(|arg| (spine_arguments(arg).len(), leaves(arg)))
                        .collect::<Vec<_>>();
                    println!("archive_counter_stack_targeted_branch_unclassified\ttarget={target}\ttail={tail:?}\tactive_prefix=none\troot_args={}\thead_signature={head_signature}\targument_shape={argument_shape:?}\tleaves={}", root_args.len(), leaves(&state));
                }
            }
            if let Some((offset, levels, size)) = hit {
                if target == 1 {
                    assert_eq!(levels.as_slice(), tail.as_slice(), "target 1 preserves stored stack");
                    let expected_cost = match tail.iter().position(|level| *level == 0) {
                        Some(zero_position) => 20 + 2 * zero_position,
                        None => 18 + 2 * tail.len(),
                    };
                    assert_eq!(offset, expected_cost, "target 1 exact re-entry cost");
                } else if tail.iter().all(|level| *level > 0) {
                    let mut expected_levels = vec![3];
                    expected_levels.extend(tail);
                    assert_eq!(levels, expected_levels, "other targets prepend level three");
                    assert_eq!(offset, 21 + 4 * tail.len(), "other-target branch cost");
                }
                println!("archive_counter_stack_targeted_branch_hit\ttarget={target}\ttail={tail:?}\tsteps={offset}\tlevels={levels:?}\tleaves={size}");
                hits += 1;
            }
            max_leaves = max_leaves.max(leaves(&state));
            assert_eq!(occurrences(&state, 99), 1, "targeted branch endpoint retains marker");
            cases += 1;
        }
    }
    println!("archive_counter_stack_targeted_branch_summary\tcases={cases}\thits={hits}\tcandidate_stacks={}	step_cap=800	leaf_caps={capped}	max_leaves={max_leaves}	marker=retained", stack_shapes.len());
}

/// Exhaustively replay the target-one unchanged-stack formula over the
/// bounded level-0..4 stack grammar used by the targeted branch screen.
/// Check the later positive-stack dispatch endpoint for all target labels,
/// including target one after its earlier same-stack re-entry.
fn archive_counter_stack_positive_branch_exact_probe() {
    let marker = Expr::Var(99);
    let suffix = vec![Expr::Var(100), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let tails = [
        vec![], vec![1], vec![2], vec![3], vec![4],
        vec![1, 2], vec![3, 1], vec![3, 2],
    ];
    let mut cases = 0usize;
    let mut max_leaves = 0usize;
    for count_minus_one in 0..=4 {
      for target in 0..=3 {
        let frame = archive_frame(target + 1);
        for tail in &tails {
            let seed = archive_tower_stack(tail, frame.clone());
            let mut expected_levels = vec![3];
            expected_levels.extend(tail);
            let expected_payload = archive_tower_stack(
                &expected_levels,
                archive_frame(target + 1),
            );
            let expected_cost = 6 * count_minus_one + 21 + 4 * tail.len();
            let mut state = apply(
                archive_active(2, archive_payload(count_minus_one + 1, 2, seed)),
                suffix.clone(),
            );
            for offset in 0..expected_cost {
                if let Some((index, payload)) = archive_active_prefix(&state, 5) {
                    assert!(
                        index != target + 1 || payload != expected_payload
                            || !spine_arguments(&state).ends_with(&suffix_refs),
                        "positive branch endpoint occurred early: target={target}, tail={tail:?}, offset={offset}"
                    );
                }
                state = lo_step(&state).expect("positive branch remains reducible");
                assert_eq!(occurrences(&state, 99), 1, "branch retains marker");
            }
            let (index, payload) = archive_active_prefix(&state, 5)
                .expect("positive branch endpoint is an active state");
            assert_eq!(index, target + 1);
            assert_eq!(payload, expected_payload, "positive branch prepends level three");
            assert!(spine_arguments(&state).ends_with(&suffix_refs));
            assert_eq!(occurrences(&state, 99), 1);
            max_leaves = max_leaves.max(leaves(&state));
            cases += 1;
        }
      }
    }
    println!("archive_counter_stack_positive_branch_exact_summary\tcases={cases}\tcounts=1..5\ttargets=0..3\tformula=6*count_minus_one+21+4*tail_len\tmax_leaves={max_leaves}\tmarker=retained");
}

/// Replay the source-index-parametric foreign-frame branch. The source index
/// chooses the pushed tower level independently of the destination label.
fn archive_counter_stack_branch_at_level_probe() {
    let marker = Expr::Var(98);
    let suffix = vec![Expr::Var(97), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let tails = [vec![], vec![1], vec![2], vec![3], vec![4], vec![1, 2], vec![3, 1], vec![3, 2]];
    let mut cases = 0usize;
    let mut max_leaves = 0usize;
    for count_minus_one in 0..=4 {
        for outer_level in 0..=3 {
            for target in 0..=3 {
                let frame = archive_frame(target + 1);
                for tail in &tails {
                    let seed = archive_tower_stack(tail, frame.clone());
                    let expected_payload =
                        archive_tower_stack(&[outer_level + 2], seed.clone());
                    let expected_cost =
                        6 * count_minus_one + 21 + 4 * tail.len();
                    let mut state = apply(
                        archive_active(
                            outer_level + 1,
                            archive_payload(
                                count_minus_one + 1,
                                outer_level + 1,
                                seed,
                            ),
                        ),
                        suffix.clone(),
                    );
                    for offset in 0..expected_cost {
                        if let Some((index, payload)) = archive_active_prefix(&state, 5) {
                            assert!(
                                index != target + 1 || payload != expected_payload
                                    || !spine_arguments(&state).ends_with(&suffix_refs),
                                "parameterized endpoint occurred early: outer={outer_level}, target={target}, tail={tail:?}, offset={offset}"
                            );
                        }
                        state = lo_step(&state)
                            .expect("parameterized branch remains reducible");
                        assert_eq!(occurrences(&state, 98), 1, "branch retains marker");
                    }
                    let (index, payload) = archive_active_prefix(&state, 5)
                        .expect("parameterized branch endpoint is active");
                    assert_eq!(index, target + 1);
                    assert_eq!(
                        payload,
                        expected_payload,
                        "source level controls pushed tower; target controls destination"
                    );
                    assert!(spine_arguments(&state).ends_with(&suffix_refs));
                    assert_eq!(occurrences(&state, 98), 1);
                    max_leaves = max_leaves.max(leaves(&state));
                    cases += 1;
                }
            }
        }
    }
    println!(
        "archive_counter_stack_branch_at_level_summary\tcases={cases}\tcounts=1..5\touter_levels=0..3\ttargets=0..3\tformula=6*count_minus_one+21+4*tail_len\tmax_leaves={max_leaves}\tmarker=retained"
    );
}

/// Test whether a target-selected, one-unit stack branch can hand off into
/// the separately proved B-power depth-increment family. Each case begins at
/// the exact 21-step branch endpoint, then follows deterministic strict LO
/// reductions and checks B-depths 1..5 at the same active target.
fn archive_counter_stack_bpower_handoff_probe() {
    let marker = Expr::Var(101);
    let suffix = vec![Expr::Var(102), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut cases = 0usize;
    let mut hits = 0usize;
    let mut capped = 0usize;
    let mut max_leaves = 0usize;
    for outer_level in 0..=3 {
        for target in 0..=3 {
            let frame = archive_frame(target + 1);
            let start = apply(
                archive_active(
                    outer_level + 1,
                    archive_payload(1, outer_level + 1, frame.clone()),
                ),
                suffix.clone(),
            );
            let mut state = reduce_exactly(start, 21);
            let (branch_index, branch_payload) = archive_active_prefix(&state, 6)
                .expect("count-one branch reaches an active endpoint");
            assert_eq!(branch_index, target + 1);
            assert_eq!(
                branch_payload,
                archive_tower_stack(&[outer_level + 2], frame.clone()),
                "branch endpoint carries the source-index layer"
            );
            assert!(spine_arguments(&state).ends_with(&suffix_refs));

            let mut hit = None;
            let mut scanned = 0usize;
            for offset in 0..=120 {
                if let Some((index, _payload)) = archive_active_prefix(&state, 6) {
                    if index == target + 1 {
                        for depth in 1..=5 {
                            let candidate = archive_active(
                                target + 1,
                                b_iter(depth, frame.clone()),
                            );
                            if has_active_prefix_with_marker(&state, &candidate, &marker) {
                                hit = Some((offset, depth));
                                break;
                            }
                        }
                    }
                }
                if hit.is_some() || offset == 120 || leaves(&state) >= 200_000 {
                    if leaves(&state) >= 200_000 {
                        capped += 1;
                    }
                    break;
                }
                state = lo_step(&state).expect("branch continuation remains reducible");
                scanned += 1;
                assert_eq!(occurrences(&state, 101), 1, "handoff retains marker");
            }
            max_leaves = max_leaves.max(leaves(&state));
            if let Some((offset, depth)) = hit {
                println!(
                    "archive_counter_stack_bpower_handoff_hit\touter={outer_level}\ttarget={target}\tsteps_after_branch={offset}\tdepth={depth}\tleaves={}",
                    leaves(&state)
                );
                hits += 1;
            } else {
                println!(
                    "archive_counter_stack_bpower_handoff_miss\touter={outer_level}\ttarget={target}\tsteps_scanned={scanned}\tleaves={}\tmarker=retained",
                    leaves(&state)
                );
            }
            assert_eq!(occurrences(&state, 101), 1, "final state retains marker");
            cases += 1;
        }
    }
    println!(
        "archive_counter_stack_bpower_handoff_summary\tcases={cases}\thits={hits}\tdepths=1..5\tstep_cap=120\tleaf_cap=200000\tleaf_caps={capped}\tmax_leaves={max_leaves}\tmarker=retained"
    );
}

/// Replay arbitrary-index first-zero stack re-entry across positive counts.
fn archive_counter_stack_first_zero_at_level_probe() {
    let marker = Expr::Var(96);
    let suffix = vec![Expr::Var(95), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut stacks = vec![Vec::new()];
    for first in 0..=4 {
        stacks.push(vec![first]);
        for second in 0..=4 {
            stacks.push(vec![first, second]);
            for third in 0..=4 {
                stacks.push(vec![first, second, third]);
            }
        }
    }
    let mut cases = 0usize;
    let mut max_leaves = 0usize;
    for outer_level in 0..=3 {
      for target in 0..=3 {
        let frame = archive_frame(target + 1);
        for levels in &stacks {
            let Some(first_zero) = levels.iter().position(|level| *level == 0) else {
                continue;
            };
            let seed = archive_tower_stack(levels, frame.clone());
            for count_minus_one in 0..=4 {
                let expected_cost = 6 * count_minus_one + 20 + 2 * first_zero;
                let mut state = apply(
                    archive_active(
                        outer_level + 1,
                        archive_payload(count_minus_one + 1, outer_level + 1, seed.clone()),
                    ),
                    suffix.clone(),
                );
                for offset in 0..expected_cost {
                    if let Some((index, payload)) = archive_active_prefix(&state, 5) {
                        assert!(
                            index != outer_level + 1 || payload != seed
                                || !spine_arguments(&state).ends_with(&suffix_refs),
                            "first-zero endpoint occurred early: outer={outer_level}, target={target}, count={count_minus_one}, levels={levels:?}, offset={offset}"
                        );
                    }
                    state = lo_step(&state)
                        .expect("first-zero branch remains reducible before endpoint");
                    assert_eq!(occurrences(&state, 96), 1, "first-zero branch retains marker");
                }
                let (index, payload) = archive_active_prefix(&state, 5)
                    .expect("first-zero branch returns to an active stack");
                assert_eq!(index, outer_level + 1);
                assert_eq!(payload, seed, "first-zero branch restores identical stack");
                assert!(spine_arguments(&state).ends_with(&suffix_refs));
                assert_eq!(occurrences(&state, 96), 1);
                max_leaves = max_leaves.max(leaves(&state));
                cases += 1;
            }
        }
      }
    }
    println!(
        "archive_counter_stack_first_zero_at_level_summary\tcases={cases}\tcounts=1..5\touter_levels=0..3\ttargets=0..3\tformula=6*count_minus_one+20+2*first_zero_index\tmax_leaves={max_leaves}\tmarker=retained"
    );
}

/// Exercise the exhaustive Lean selector over the complete bounded stack
/// grammar, choosing growth or first-zero re-entry from the stack contents.
fn archive_counter_stack_selector_probe() {
    let marker = Expr::Var(96);
    let suffix = vec![Expr::Var(95), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut stacks = vec![Vec::new()];
    for first in 0..=4 {
        stacks.push(vec![first]);
        for second in 0..=4 {
            stacks.push(vec![first, second]);
            for third in 0..=4 {
                stacks.push(vec![first, second, third]);
            }
        }
    }
    let mut cases = 0usize;
    let mut growth_cases = 0usize;
    let mut zero_cases = 0usize;
    let mut max_leaves = 0usize;
    for outer_level in 0..=3 {
        for target in 0..=3 {
            let frame = archive_frame(target + 1);
            for levels in &stacks {
                let seed = archive_tower_stack(levels, frame.clone());
                let first_zero = levels.iter().position(|level| *level == 0);
                for count_minus_one in 0..=4 {
                    let (expected_index, expected_payload, expected_cost) =
                        if let Some(first_zero) = first_zero {
                            zero_cases += 1;
                            (
                                outer_level + 1,
                                seed.clone(),
                                6 * count_minus_one + 20 + 2 * first_zero,
                            )
                        } else {
                            growth_cases += 1;
                            let mut pushed = vec![outer_level + 2];
                            pushed.extend(levels);
                            (
                                target + 1,
                                archive_tower_stack(&pushed, frame.clone()),
                                6 * count_minus_one + 21 + 4 * levels.len(),
                            )
                        };
                    let mut state = apply(
                        archive_active(
                            outer_level + 1,
                            archive_payload(count_minus_one + 1, outer_level + 1, seed.clone()),
                        ),
                        suffix.clone(),
                    );
                    for offset in 0..expected_cost {
                        if let Some((index, payload)) = archive_active_prefix(&state, 5) {
                            assert!(
                                index != expected_index || payload != expected_payload
                                    || !spine_arguments(&state).ends_with(&suffix_refs),
                                "selector endpoint occurred early: outer={outer_level}, target={target}, count={count_minus_one}, levels={levels:?}, offset={offset}"
                            );
                        }
                        state = lo_step(&state).expect("selected branch remains reducible");
                        assert_eq!(occurrences(&state, 96), 1, "selector retains marker");
                    }
                    let (index, payload) = archive_active_prefix(&state, 5)
                        .expect("selector endpoint is active");
                    assert_eq!(index, expected_index);
                    assert_eq!(payload, expected_payload);
                    assert!(spine_arguments(&state).ends_with(&suffix_refs));
                    assert_eq!(occurrences(&state, 96), 1);
                    max_leaves = max_leaves.max(leaves(&state));
                    cases += 1;
                }
            }
        }
    }
    println!(
        "archive_counter_stack_selector_summary\tcases={cases}\tgrowth_cases={growth_cases}\tfirst_zero_cases={zero_cases}\tcounts=1..5\touter_levels=0..3\ttargets=0..3\tmax_leaves={max_leaves}\tmarker=retained"
    );
}

/// Replay the shared zero-bit dispatcher into a concrete B06 positive state,
/// then check the exact native state transition with both generated records
/// and a retained caller marker.
fn archive_counter_stack_bit_dispatcher_zero_probe() {
    let frame = archive_frame(2);
    let seed = app(tower(2), app(Expr::S, frame));
    let selected = archive_active(2, archive_payload(1, 2, seed.clone()));
    let other = Expr::Var(90);
    let caller = vec![Expr::Var(91)];
    let c = app(Expr::S, b());
    let d = app(c, Expr::S);
    let start = apply(
        app(app(app(Expr::S, Expr::S), app(Expr::S, b())), Expr::S),
        [selected.clone(), other.clone()],
    );
    let start = apply(start, caller.clone());
    let residual = vec![other.clone(), app(app(d.clone(), selected.clone()), other.clone())];
    let mut term = start;
    let expected_prefix_lengths = [2 + caller.len(), 1 + caller.len(), caller.len()];
    for (index, expected_length) in expected_prefix_lengths.into_iter().enumerate() {
        let (next, address) = lo_step_with_address(&term).expect("dispatcher LO step exists");
        assert_eq!(
            address,
            "L".repeat(expected_length),
            "forced dispatcher redex address at step {index}"
        );
        term = next;
        assert_eq!(occurrences(&term, 91), 1, "caller marker is retained");
    }
    assert_eq!(
        term,
        apply(
            selected.clone(),
            residual.clone().into_iter().chain(caller.clone())
        )
    );

    let mut expected_history = archive_positive_payload_history(1, 0, &seed);
    expected_history.extend(residual);
    expected_history.extend(caller);
    let expected = apply(
        archive_active(2, archive_payload(0, 2, seed)),
        expected_history,
    );
    for _ in 0..6 {
        term = lo_step(&term).expect("B06 state transition remains reducible");
        assert_eq!(occurrences(&term, 91), 1, "caller marker survives B06 transition");
    }
    assert_eq!(term, expected, "dispatcher and B06 transition compose exactly");
    println!(
        "archive_counter_stack_bit_dispatcher_zero\tdispatch_steps=3\tb06_steps=6\tcaller_marker=retained\tendpoint=exact"
    );
}

/// Replay the supplied-one branch of the shared dispatcher into the right
/// continuation, then check the exact B06 transition and its three records.
fn archive_counter_stack_bit_dispatcher_one_probe() {
    let frame = archive_frame(2);
    let seed = app(tower(2), app(Expr::S, frame));
    let selected = archive_active(2, archive_payload(1, 2, seed.clone()));
    let other = Expr::Var(90);
    let caller = vec![Expr::Var(91)];
    let b = b();
    let c = app(Expr::S, b.clone());
    let d = app(c.clone(), b.clone());
    let v = apply(app(other.clone(), app(b.clone(), other.clone())), [selected.clone()]);
    let middle = app(app(other.clone(), selected.clone()), v.clone());
    let w = apply(app(other.clone(), app(d.clone(), other.clone())), [selected.clone()]);
    let start = apply(
        app(app(app(Expr::S, Expr::S), c), b),
        [other.clone(), selected.clone()],
    );
    let mut term = apply(start, caller.clone());
    let expected_prefix_lengths = [
        2 + caller.len(),
        1 + caller.len(),
        1 + caller.len(),
        caller.len(),
        2 + caller.len(),
        2 + caller.len(),
        1 + caller.len(),
        2 + caller.len(),
        1 + caller.len(),
    ];
    for (index, expected_length) in expected_prefix_lengths.into_iter().enumerate() {
        let (next, address) = lo_step_with_address(&term).expect("dispatcher LO step exists");
        assert_eq!(
            address,
            "L".repeat(expected_length),
            "forced one-branch redex address at step {index}"
        );
        term = next;
        assert_eq!(occurrences(&term, 91), 1, "caller marker is retained");
    }
    let residual = vec![v, middle, w];
    assert_eq!(
        term,
        apply(
            selected.clone(),
            residual.clone().into_iter().chain(caller.clone())
        )
    );

    let mut expected_history = archive_positive_payload_history(1, 0, &seed);
    expected_history.extend(residual);
    expected_history.extend(caller.clone());
    let expected = apply(
        archive_active(2, archive_payload(0, 2, seed)),
        expected_history,
    );
    for _ in 0..6 {
        term = lo_step(&term).expect("B06 state transition remains reducible");
        assert_eq!(occurrences(&term, 91), 1, "caller marker survives B06 transition");
    }
    assert_eq!(term, expected, "one-bit dispatcher and B06 step compose exactly");
    println!(
        "archive_counter_stack_bit_dispatcher_one\tdispatch_steps=9\tb06_steps=6\tcaller_marker=retained\tendpoint=exact"
    );
}

/// Inspect the concrete LO corridor after a proved zero-sentinel re-entry,
/// checking for immediate same-stack recurrence or another active state.
fn archive_counter_stack_selector_follow_on_probe() {
    let screen_only = std::env::args()
        .any(|arg| arg == "--archive-target-indexed-history-screen-only");
    let two_zero_only = std::env::args()
        .any(|arg| arg == "--archive-two-zero-handoff-only");
    let three_zero_trace_only = std::env::args()
        .any(|arg| arg == "--archive-three-zero-trace-only");
    let mixed_zero_history_only = std::env::args()
        .any(|arg| arg == "--archive-mixed-zero-history-only");
    let marker = Expr::Var(96);
    let suffix = vec![Expr::Var(95), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut tails = vec![
        vec![0], vec![0, 2], vec![0, 1, 2], vec![1, 0], vec![2, 0], vec![1, 2, 0],
        vec![1, 0, 2], vec![2, 1, 0], vec![2, 0, 1],
        vec![0, 0], vec![0, 0, 0], vec![0, 1, 0], vec![1, 0, 0], vec![1, 0, 1, 0],
        vec![2, 0, 0, 1], vec![2, 0, 1, 0],
        vec![1, 0, 0, 0, 2], vec![2, 0, 0, 0, 1],
    ];
    if mixed_zero_history_only {
        tails.clear();
        for length in 1..=4 {
            for mut code in 0..3usize.pow(length as u32) {
                let mut levels = vec![0; length];
                for level in levels.iter_mut().rev() {
                    *level = code % 3;
                    code /= 3;
                }
                if levels.contains(&0) && levels.iter().any(|level| *level > 0) {
                    tails.push(levels);
                }
            }
        }
    }
    let mut cases = 0usize;
    let mut same_stack_hits = 0usize;
    let mut first_target_hits = 0usize;
    let mut counter_bridge_hits = 0usize;
    let mut tower_stack_hits = 0usize;
    let mut tower_stack_transitions = 0usize;
    let mut history_delta_counts: BTreeMap<usize, usize> = BTreeMap::new();
    let mut unique_payloads: Vec<Expr> = Vec::new();
    let mut step_caps = 0usize;
    let mut leaf_caps = 0usize;
    let mut max_leaves = 0usize;
    for outer_level in 0..=3 {
        if (two_zero_only || three_zero_trace_only || mixed_zero_history_only) && outer_level != 0 {
            continue;
        }
        for target in 0..=3 {
            if (two_zero_only || three_zero_trace_only || mixed_zero_history_only) && target != 0 {
                continue;
            }
            let frame = archive_frame(target + 1);
            let active_index = target + 1;
            let counter_stacks = [
                vec![], vec![0], vec![1], vec![2], vec![3], vec![1, 2],
                vec![2, 1], vec![1, 0],
            ];
            let mut counter_candidates = Vec::new();
            for reset in 0..=3 {
                let archived = app(tower(reset + 1), app(Expr::S, frame.clone()));
                let step = app(Expr::S, frame.clone());
                for levels in &counter_stacks {
                    let seed = archive_tower_stack(levels, archived.clone());
                    let b_seed = archive_zero_iterator_tail(&step, &seed);
                    for count in 0..=3 {
                        for (phase, phase_seed) in
                            [("A", seed.clone()), ("B", b_seed.clone())]
                        {
                            counter_candidates.push((
                                format!("reset={reset},levels={levels:?},count={count},phase={phase}"),
                                archive_payload(count, active_index, phase_seed),
                            ));
                        }
                    }
                }
            }
            for levels in &tails {
                if (two_zero_only && levels.as_slice() != [0, 0])
                    || (three_zero_trace_only && levels.as_slice() != [0, 0, 0])
                    || (mixed_zero_history_only
                        && (!levels.contains(&0) || !levels.iter().any(|level| *level > 0)))
                {
                    continue;
                }
                let first_zero = levels.iter().position(|level| *level == 0).unwrap();
                let seed = archive_tower_stack(levels, frame.clone());
                let rest = levels[first_zero + 1..].to_vec();
                let active_rest_start = rest.iter().rposition(|level| *level == 0)
                    .map_or(0, |last_zero| last_zero + 1);
                let active_rest = rest[active_rest_start..].to_vec();
                let rest_stack = archive_tower_stack(&active_rest, frame.clone());
                let target_payload = app(b(), rest_stack.clone());
                let rest_cost = rest.iter().map(|level| if *level == 0 { 7 } else { 2 }).sum::<usize>();
                let entry_cost = 20 + 2 * first_zero;
                let mut state = apply(
                    archive_active(
                        outer_level + 1,
                        archive_payload(1, outer_level + 1, seed.clone()),
                    ),
                    suffix.clone(),
                );
                for _ in 0..entry_cost {
                    state = lo_step(&state).expect("zero-sentinel entry path remains reducible");
                }
                let (index, payload) = archive_active_prefix(&state, 5)
                    .expect("proved zero-sentinel entry is active");
                assert_eq!(index, outer_level + 1);
                assert_eq!(payload, seed);
                assert!(spine_arguments(&state).ends_with(&suffix_refs));
                let entry_args = spine_arguments(&state);
                let entry_arity = spine_arguments(&archive_active(index, payload.clone())).len();
                let entry_history = entry_args[entry_arity..entry_args.len() - suffix.len()]
                    .iter().map(|term| (*term).clone()).collect::<Vec<_>>();

                let mut found = false;
                let mut first_target_seen = false;
                let mut previous_tower_hit: Option<(usize, usize, Vec<Expr>)> = None;
                let mut terminal_macro_state_checks = 0usize;
                let mut terminal_macro_state_matches = 0usize;
                let mut indexed_terminal_cell_checks = 0usize;
                let mut indexed_terminal_cell_matches = 0usize;
                let mut indexed_terminal_cell_subterm_checks = 0usize;
                let mut indexed_terminal_cell_subterm_matches = 0usize;
                for offset in 1..=512 {
                    let (next_state, redex_address) = lo_step_with_address(&state)
                        .expect("zero-sentinel follow-on remains reducible");
                    if outer_level == 0 && target == 0
                        && (levels.as_slice() == [0] || levels.as_slice() == [0, 0]
                            || (three_zero_trace_only && levels.as_slice() == [0, 0, 0])
                            || (mixed_zero_history_only && levels.as_slice() == [0, 1, 0]))
                        && (1..=41).contains(&offset)
                        && (!(mixed_zero_history_only && levels.as_slice() == [0, 1, 0])
                            || (14..=24).contains(&offset))
                    {
                        if offset == 5 && levels.as_slice() == [0] {
                            let prefix_payload = seed.clone();
                            let prefix_seed = apply(tower(2), [prefix_payload.clone()]);
                            let prefix_tail = apply(tower(0), [prefix_payload, prefix_seed.clone()]);
                            let prefix_cell = apply(frame.clone(), [app(b(), frame.clone()), prefix_seed.clone()]);
                            let mut prefix_args = vec![prefix_seed, prefix_cell, prefix_tail];
                            prefix_args.extend(entry_history.clone());
                            prefix_args.extend(suffix.clone());
                            let expected_prefix = apply(Expr::S, std::iter::once(Expr::S)
                                .chain(std::iter::once(frame.clone())).chain(prefix_args));
                            assert_eq!(next_state, expected_prefix,
                                "five-step Rust state matches the formal first-zero queue residual");
                        }
                        if offset == 5 && levels.as_slice() == [0, 0] {
                            let queue_stack = archive_tower_stack(&[0], frame.clone());
                            let prefix_seed = apply(tower(2), [seed.clone()]);
                            let prefix_tail = apply(tower(0), [seed.clone(), prefix_seed.clone()]);
                            let prefix_cell = apply(queue_stack.clone(), [
                                app(b(), queue_stack.clone()), prefix_seed.clone(),
                            ]);
                            let mut prefix_args = vec![prefix_seed, prefix_cell, prefix_tail];
                            prefix_args.extend(entry_history.clone());
                            prefix_args.extend(suffix.clone());
                            let expected_prefix = apply(Expr::S, std::iter::once(Expr::S)
                                .chain(std::iter::once(queue_stack)).chain(prefix_args));
                            assert_eq!(next_state, expected_prefix,
                                "five-step Rust state matches the `[0,0]` queue residual");
                        }
                        let labels = [
                            ("frame", &frame),
                            ("seed", &seed),
                            ("rest_stack", &rest_stack),
                            ("target_payload", &target_payload),
                        ];
                        let redex = expr_at_address(&state, &redex_address);
                        println!("archive_counter_stack_selector_follow_on_local_step\toffset={offset}\taddress={redex_address}\tredex={}",
                            pretty_labeled(redex, &labels, 24));
                        if mixed_zero_history_only && levels.as_slice() == [0, 1, 0]
                            && matches!(offset, 5 | 14 | 16 | 23 | 24)
                        {
                            let args = spine_arguments(&next_state);
                            if offset == 16 {
                                assert_eq!(args[0], &b(),
                                    "the mixed residual begins with a B B frame spine");
                                assert_eq!(args[1], &b(),
                                    "the mixed residual begins with a B B frame spine");
                                assert_eq!(args[2], &frame,
                                    "the mixed residual begins with a B B frame spine");
                            }
                            let prefix = args.iter().take(8)
                                .map(|term| pretty_labeled(term, &labels, 12))
                                .collect::<Vec<_>>().join(" | ");
                            println!("archive_mixed_zero_context_state\toffset={offset}\tspine_args={}\tprefix={prefix}",
                                args.len());
                        }
                        if three_zero_trace_only && levels.as_slice() == [0, 0, 0]
                            && matches!(offset, 5 | 7 | 14 | 15 | 21 | 22 | 28 | 29)
                        {
                            let args = spine_arguments(&next_state);
                            let prefix = args.iter().take(16)
                                .map(|term| pretty_labeled(term, &labels, 32))
                                .collect::<Vec<_>>().join(" | ");
                            println!("archive_three_zero_context_state\toffset={offset}\targs={}	{prefix}",
                                args.len());
                        }
                        if screen_only && (15..=41).contains(&offset) {
                            let local_current = b_iter(1, frame.clone());
                            let local_next = b_iter(2, frame.clone());
                            let local_seed = app(tower(2), local_current.clone());
                            let terminal_relay = apply(
                                tower(0),
                                [local_current.clone(), local_seed.clone()],
                            );
                            let terminal_generated = apply(
                                tower(1),
                                [local_current.clone(), terminal_relay.clone()],
                            );
                            let terminal_entry8 = apply(
                                frame.clone(),
                                [terminal_relay.clone(), terminal_generated.clone()],
                            );
                            let terminal_entry9 = apply(
                                frame.clone(),
                                [local_seed.clone(), terminal_relay.clone()],
                            );
                            let state_labels = [
                                ("terminal_generated", &terminal_generated),
                                ("terminal_entry8", &terminal_entry8),
                                ("terminal_entry9", &terminal_entry9),
                                ("terminal_relay", &terminal_relay),
                                ("frame", &frame),
                                ("current", &local_current),
                                ("next", &local_next),
                                ("indexed_seed", &local_seed),
                                ("target_payload", &target_payload),
                            ];
                            let state_args = spine_arguments(&next_state);
                            if matches!(offset, 15 | 23 | 31 | 39 | 41) {
                                let state_prefix = state_args.iter().take(20)
                                    .map(|term| pretty_labeled(term, &state_labels, 24))
                                    .collect::<Vec<_>>().join(" | ");
                                println!("archive_counter_stack_selector_follow_on_local_state\toffset={offset}\targs={}\tprefix={state_prefix}",
                                    state_args.len());
                            }
                            let macro_candidates = [
                                ("frame", frame.clone()),
                                ("current", local_current.clone()),
                                ("next", local_next.clone()),
                                ("indexed_seed", local_seed.clone()),
                                ("B_current", app(b(), local_current.clone())),
                            ];
                            for remaining in 0..=4 {
                                for (a_name, a_term) in &macro_candidates {
                                    for (x_name, x_term) in &macro_candidates {
                                        if state_args.len() >= 4 {
                                            terminal_macro_state_checks += 1;
                                            let suffix = state_args[4..]
                                                .iter()
                                                .map(|term| (*term).clone())
                                                .collect::<Vec<_>>();
                                            if terminal_positive_macro_state(
                                                remaining,
                                                a_term,
                                                x_term,
                                                suffix,
                                            ) == next_state
                                            {
                                                terminal_macro_state_matches += 1;
                                                println!("archive_counter_stack_selector_follow_on_terminal_state_match\toffset={offset}\tremaining={remaining}\ta={a_name}\tx={x_name}");
                                            }
                                        }
                                    }
                                }
                            }
                            let active_candidates = [
                                ("frame", frame.clone()),
                                ("current", local_current.clone()),
                                ("next", local_next.clone()),
                            ];
                            for (a_name, a_term) in &active_candidates {
                                let seed_candidates = [
                                    ("indexed_seed", local_seed.clone()),
                                    ("current", local_current.clone()),
                                    ("next", local_next.clone()),
                                    ("tower2_a", apply(tower(2), [a_term.clone()])),
                                ];
                                for (seed_name, seed_term) in &seed_candidates {
                                    for level in 1..=4 {
                                        indexed_terminal_cell_checks += 1;
                                        let cell = apply(
                                            tower(level),
                                            [a_term.clone(), seed_term.clone()],
                                        );
                                        indexed_terminal_cell_subterm_checks += 1;
                                        let mut paths = Vec::new();
                                        collect_subterm_paths(
                                            &next_state,
                                            &cell,
                                            "",
                                            &mut paths,
                                        );
                                        for path in paths {
                                            indexed_terminal_cell_subterm_matches += 1;
                                            println!("archive_counter_stack_selector_follow_on_indexed_cell_subterm_match\toffset={offset}\tlevel={level}\ta={a_name}\tseed={seed_name}\tpath={path}");
                                        }
                                        let cell_args = spine_arguments(&cell);
                                        if state_args.len() >= cell_args.len()
                                            && state_args[..cell_args.len()] == cell_args
                                        {
                                            let suffix = state_args[cell_args.len()..]
                                                .iter()
                                                .map(|term| (*term).clone())
                                                .collect::<Vec<_>>();
                                            if apply(cell, suffix) == next_state {
                                                indexed_terminal_cell_matches += 1;
                                                println!("archive_counter_stack_selector_follow_on_indexed_cell_match\toffset={offset}\tlevel={level}\ta={a_name}\tseed={seed_name}");
                                            }
                                        }
                                    }
                                }
                            }
                            if offset == 41 {
                                println!("archive_counter_stack_selector_follow_on_terminal_state_screen\tchecks={terminal_macro_state_checks}\tmatches={terminal_macro_state_matches}");
                                println!("archive_counter_stack_selector_follow_on_indexed_cell_screen\tchecks={indexed_terminal_cell_checks}\tmatches={indexed_terminal_cell_matches}");
                                println!("archive_counter_stack_selector_follow_on_indexed_cell_subterm_screen\tchecks={indexed_terminal_cell_subterm_checks}\tmatches={indexed_terminal_cell_subterm_matches}");
                            }
                        }
                    }
                    state = next_state;
                    assert_eq!(occurrences(&state, 96), 1, "follow-on retains marker");
                    if let Some((active_index, active_payload)) = archive_active_prefix(&state, 5) {
                        if active_index == outer_level + 1 && active_payload == seed {
                            same_stack_hits += 1;
                            println!("archive_counter_stack_selector_follow_on_same_stack\touter={outer_level}\ttarget={target}\tlevels={levels:?}\toffset={offset}");
                            found = true;
                            break;
                        }
                        let grammar_match = counter_candidates
                            .iter()
                            .find(|(_, candidate)| *candidate == active_payload)
                            .map(|(label, _)| label.as_str());
                        if let Some(label) = grammar_match {
                            counter_bridge_hits += 1;
                            println!("archive_counter_stack_selector_follow_on_counter_hit\touter={outer_level}\ttarget={target}\tlevels={levels:?}\toffset={offset}\tactive={active_index}\t{label}");
                            found = true;
                            break;
                        }
                        if active_index == target + 1 {
                            if let Some(depth) = (0..=8).find(|depth|
                                active_payload == b_iter(*depth, rest_stack.clone()))
                            {
                                tower_stack_hits += 1;
                                let args = spine_arguments(&state);
                                let active_arity = spine_arguments(&archive_active(active_index, active_payload.clone())).len();
                                let current_history = args[active_arity..args.len() - suffix.len()]
                                    .iter().map(|term| (*term).clone()).collect::<Vec<_>>();
                                if let Some((previous_depth, previous_offset, previous_history)) = &previous_tower_hit {
                                    assert_eq!(depth, *previous_depth + 1,
                                        "target-active B-stack depths advance consecutively");
                                    let expected_gap = 8 * (*previous_depth + target + 1) + 10 + 2 * active_rest.len();
                                    assert_eq!(offset - *previous_offset, expected_gap,
                                        "target-active B-stack increment has the indexed delay after peeling the rest stack");
                                    assert!(current_history.ends_with(previous_history.as_slice()),
                                        "a B-stack increment prepends new history before the previous history");
                                    let delta = current_history.len() - previous_history.len();
                                    let expected_delta = 3 * *previous_depth + 3 * target + 7 + active_rest.len();
                                    assert_eq!(delta, expected_delta,
                                        "B-stack increment prepends the predicted history block length");
                                    if mixed_zero_history_only && first_zero == 0
                                        && *previous_depth == 1
                                    {
                                        if levels.len() >= 2
                                            && levels.first() == Some(&0)
                                            && levels.last() == Some(&0)
                                            && levels[1..levels.len() - 1].iter().all(|level| *level > 0)
                                        {
                                            assert_eq!(entry_cost + offset,
                                                68 + 8 * target + 2 * (levels.len() - 2),
                                                "a zero-positive-run-zero route reaches B-depth two at the Lean composite cost");
                                        }
                                        let first_positive = levels.iter()
                                            .position(|level| *level > 0)
                                            .expect("mixed list has a positive layer");
                                        let zero_prefix_then_positive =
                                            levels[first_positive..].iter().all(|level| *level > 0);
                                        if zero_prefix_then_positive {
                                            let zeros = first_positive.saturating_sub(1);
                                            let positives = levels.len() - first_positive;
                                            assert_eq!(entry_cost + offset - expected_gap,
                                                35 + 7 * zeros + 2 * positives,
                                                "zero-prefix handoff reaches B-depth one at its predicted exact cost");
                                            assert_eq!(entry_cost + offset,
                                                61 + 7 * zeros + 4 * positives,
                                                "zero-prefix positive-stack route reaches B-depth two at the Lean composite cost");
                                        }
                                    }
                                    if outer_level == 0 && target == 0
                                        && levels.as_slice() == [0] && *previous_depth == 1
                                    {
                                        assert_eq!(entry_cost + offset, 61,
                                            "count-one counter entry, first-zero handoff, and depth-one increment total 61 contractions");
                                        let current = b_iter(*previous_depth, frame.clone());
                                        let next = b_iter(*previous_depth + 1, frame.clone());
                                        let predecessor = b_iter(*previous_depth - 1, frame.clone());
                                        let indexed_seed = app(tower(active_index + 1), current.clone());
                                        let mut expected_history = vec![indexed_seed.clone()];
                                        for relay_index in 0..(*previous_depth + active_index + 1) {
                                            let relay_base = if relay_index == 0 {
                                                frame.clone()
                                            } else {
                                                b_iter(relay_index, frame.clone())
                                            };
                                            let relay = apply(relay_base, [next.clone(), indexed_seed.clone()]);
                                            let generated = app(
                                                app(tower(active_index), current.clone()),
                                                relay.clone(),
                                            );
                                            expected_history.extend([
                                                generated.clone(),
                                                apply(predecessor.clone(), [relay.clone(), generated]),
                                                apply(current.clone(), [indexed_seed.clone(), relay]),
                                            ]);
                                        }
                                        let labels = [
                                            ("frame", &frame),
                                            ("seed", &seed),
                                            ("rest_stack", &rest_stack),
                                            ("target_payload", &target_payload),
                                            ("indexed_seed", &indexed_seed),
                                        ];
                                        if let Some(entry) = current_history[..delta]
                                            .iter().zip(&expected_history)
                                            .position(|(actual, expected)| actual != expected)
                                        {
                                            println!("archive_counter_stack_selector_follow_on_history_candidate_miss\tindex={active_index}\tdepth={}	entry={entry}\tactual={}\texpected={}",
                                                previous_depth,
                                                pretty_labeled(&current_history[entry], &labels, 48),
                                                pretty_labeled(&expected_history[entry], &labels, 48));
                                        } else {
                                            println!("archive_counter_stack_selector_follow_on_history_block_matched\tindex={active_index}\tdepth={}	entries={}",
                                                previous_depth, expected_history.len());
                                        }
                                        let candidates = [
                                            ("frame", frame.clone()),
                                            ("current", current.clone()),
                                            ("next", next.clone()),
                                            ("indexed_seed", indexed_seed.clone()),
                                            ("B_current", app(b(), current.clone())),
                                        ];
                                        let mut terminal_record_hits = 0usize;
                                        for (x_label, x_term) in &candidates {
                                            for (a_label, a_term) in &candidates {
                                                for terminal_index in 1..=4 {
                                                    let record = terminal_runtime_record(
                                                        terminal_index, a_term, x_term,
                                                    );
                                                    for start in 0..=delta - record.len() {
                                                        if current_history[start..start + record.len()]
                                                            == record
                                                        {
                                                            terminal_record_hits += 1;
                                                            println!("archive_counter_stack_selector_follow_on_terminal_record_hit\tstart={start}\tindex={terminal_index}\tx={x_label}\ta={a_label}");
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        println!("archive_counter_stack_selector_follow_on_terminal_record_screen\thits={terminal_record_hits}");
                                        for (queue_index, queue_depth) in [(0usize, 1usize), (1, 0)] {
                                            let queue_base = apply(
                                                Expr::S,
                                                [tower(queue_index), tower(1)],
                                            );
                                            let queue_q = b_iter(queue_depth, queue_base.clone());
                                            let queue_x = app(b(), queue_q.clone());
                                            let queue_y = app(tower(1), queue_x.clone());
                                            let queue_a = app(b(), queue_x.clone());
                                            let mut queue_block = Vec::new();
                                            for terminal_layer in 0..queue_index {
                                                queue_block.extend(terminal_runtime_record(
                                                    terminal_layer,
                                                    &queue_a,
                                                    &queue_x,
                                                ));
                                            }
                                            let terminal_cell = apply(
                                                queue_base.clone(),
                                                [queue_a.clone(), queue_y.clone()],
                                            );
                                            let terminal_z = app(
                                                app(tower(0), queue_x.clone()),
                                                terminal_cell.clone(),
                                            );
                                            let terminal_q_cell = apply(
                                                queue_q.clone(),
                                                [terminal_cell.clone(), terminal_z.clone()],
                                            );
                                            let terminal_g = apply(
                                                queue_x.clone(),
                                                [queue_y.clone(), terminal_cell],
                                            );
                                            queue_block.extend([
                                                queue_y.clone(),
                                                terminal_z,
                                                terminal_q_cell,
                                                terminal_g,
                                            ]);
                                            for cell_depth in 1..=queue_depth + 1 {
                                                let cell = apply(
                                                    b_iter(cell_depth, queue_base.clone()),
                                                    [queue_a.clone(), queue_y.clone()],
                                                );
                                                let z = app(
                                                    app(tower(0), queue_x.clone()),
                                                    cell.clone(),
                                                );
                                                let w = apply(
                                                    queue_q.clone(),
                                                    [cell.clone(), z.clone()],
                                                );
                                                let v = apply(
                                                    queue_x.clone(),
                                                    [queue_y.clone(), cell],
                                                );
                                                queue_block.extend([z, w, v]);
                                            }
                                            println!("archive_counter_stack_selector_follow_on_queue_block_screen\tindex={queue_index}\tdepth={queue_depth}\tmatches={}",
                                                current_history[..delta] == queue_block);
                                        }
                                        let target_base = frame.clone();
                                        let target_depth = *previous_depth;
                                        let target_q = b_iter(target_depth - 1, target_base.clone());
                                        let target_x = b_iter(target_depth, target_base.clone());
                                        let target_y = apply(tower(active_index + 1), [target_x.clone()]);
                                        let target_a = b_iter(target_depth + 1, target_base.clone());
                                        let mut target_block = Vec::new();
                                        for terminal_layer in 0..active_index {
                                            target_block.extend(terminal_runtime_record(
                                                terminal_layer,
                                                &target_a,
                                                &target_x,
                                            ));
                                        }
                                        let target_cell = apply(
                                            target_base.clone(),
                                            [target_a.clone(), target_y.clone()],
                                        );
                                        let target_z = app(
                                            app(tower(0), target_x.clone()),
                                            target_cell.clone(),
                                        );
                                        let target_q_cell = apply(
                                            target_q.clone(),
                                            [target_cell.clone(), target_z.clone()],
                                        );
                                        let target_g = apply(
                                            target_x.clone(),
                                            [target_y.clone(), target_cell],
                                        );
                                        target_block.extend([
                                            target_y.clone(),
                                            target_z,
                                            target_q_cell,
                                            target_g,
                                        ]);
                                        for cell_depth in 1..=target_depth {
                                            let cell = apply(
                                                b_iter(cell_depth, target_base.clone()),
                                                [target_a.clone(), target_y.clone()],
                                            );
                                            let z = app(
                                                app(tower(0), target_x.clone()),
                                                cell.clone(),
                                            );
                                            let w = apply(
                                                target_q.clone(),
                                                [cell.clone(), z.clone()],
                                            );
                                            let v = apply(
                                                target_x.clone(),
                                                [target_y.clone(), cell],
                                            );
                                            target_block.extend([z, w, v]);
                                        }
                                        println!("archive_counter_stack_selector_follow_on_indexed_queue_block_screen\tindex={active_index}\tdepth={target_depth}\tmatches={}",
                                            current_history[..delta] == target_block);
                                        if let Some(entry) = current_history[..delta]
                                            .iter().zip(&target_block)
                                            .position(|(actual, expected)| actual != expected)
                                        {
                                            let labels = [
                                                ("frame", &frame),
                                                ("current", &current),
                                                ("next", &next),
                                                ("indexed_seed", &indexed_seed),
                                                ("target_y", &target_y),
                                                ("target_base", &target_base),
                                            ];
                                            println!("archive_counter_stack_selector_follow_on_indexed_queue_block_miss\tentry={entry}\tactual={}\texpected={}",
                                                pretty_labeled(&current_history[entry], &labels, 64),
                                                pretty_labeled(&target_block[entry], &labels, 64));
                                        }
                                        let mut hybrid_block = vec![indexed_seed.clone()];
                                        for relay_index in 0..target_depth + 1 {
                                            let relay_base = if relay_index == 0 {
                                                frame.clone()
                                            } else {
                                                b_iter(relay_index, frame.clone())
                                            };
                                            let relay = apply(
                                                relay_base,
                                                [next.clone(), indexed_seed.clone()],
                                            );
                                            let generated = apply(
                                                tower(active_index),
                                                [current.clone(), relay.clone()],
                                            );
                                            hybrid_block.extend([
                                                generated.clone(),
                                                apply(predecessor.clone(), [relay.clone(), generated]),
                                                apply(current.clone(), [indexed_seed.clone(), relay]),
                                            ]);
                                        }
                                        for terminal_level in 1..=active_index {
                                            let relay = apply(
                                                tower(terminal_level - 1),
                                                [current.clone(), indexed_seed.clone()],
                                            );
                                            let generated = apply(
                                                tower(terminal_level),
                                                [current.clone(), relay.clone()],
                                            );
                                            hybrid_block.extend([
                                                generated.clone(),
                                                apply(frame.clone(), [relay, generated]),
                                                apply(frame.clone(), [indexed_seed.clone(),
                                                    apply(tower(terminal_level - 1),
                                                        [current.clone(), indexed_seed.clone()])]),
                                            ]);
                                        }
                                        println!("archive_counter_stack_selector_follow_on_hybrid_history_screen\tindex={active_index}\tdepth={target_depth}\tmatches={}",
                                            current_history[..delta] == hybrid_block);
                                        if let Some(entry) = current_history[..delta]
                                            .iter().zip(&hybrid_block)
                                            .position(|(actual, expected)| actual != expected)
                                        {
                                            let labels = [
                                                ("frame", &frame),
                                                ("current", &current),
                                                ("next", &next),
                                                ("indexed_seed", &indexed_seed),
                                            ];
                                            println!("archive_counter_stack_selector_follow_on_hybrid_history_miss\tentry={entry}\tactual={}\texpected={}",
                                                pretty_labeled(&current_history[entry], &labels, 64),
                                                pretty_labeled(&hybrid_block[entry], &labels, 64));
                                        }
                                        if outer_level == 0 && target == 0
                                            && levels.as_slice() == [0, 0]
                                            && *previous_depth == 1
                                        {
                                            assert_eq!(entry_cost + offset, 68,
                                                "count-one entry, two-zero handoff, and indexed depth increment total 68 contractions");
                                            assert_eq!(
                                                &current_history[..delta],
                                                hybrid_block.as_slice(),
                                                "two-zero history is followed by the exact indexed growth block",
                                            );
                                        }
                                        if screen_only {
                                            let labels = [
                                                ("frame", &frame),
                                                ("current", &current),
                                                ("next", &next),
                                                ("indexed_seed", &indexed_seed),
                                            ];
                                            for (entry, term) in current_history[..delta].iter().enumerate() {
                                                println!("archive_target_indexed_history_entry\tindex={entry}\tterm={}",
                                                    pretty_labeled(term, &labels, 80));
                                            }
                                            let mut cases = 0usize;
                                            let mut matches = 0usize;
                                            for test_index in 1..=5 {
                                                let test_frame = archive_frame(test_index);
                                                for test_depth in 1..=5 {
                                                    cases += 1;
                                                    let test_current = b_iter(test_depth, test_frame.clone());
                                                    let test_next = b_iter(test_depth + 1, test_frame.clone());
                                                    let test_predecessor = b_iter(test_depth - 1, test_frame.clone());
                                                    let test_seed = apply(
                                                        tower(test_index + 1),
                                                        [test_current.clone()],
                                                    );
                                                    let mut test_block = vec![test_seed.clone()];
                                                    for relay_index in 0..=test_depth {
                                                        let relay_base = if relay_index == 0 {
                                                            test_frame.clone()
                                                        } else {
                                                            b_iter(relay_index, test_frame.clone())
                                                        };
                                                        let relay = apply(
                                                            relay_base,
                                                            [test_next.clone(), test_seed.clone()],
                                                        );
                                                        let generated = apply(
                                                            tower(test_index),
                                                            [test_current.clone(), relay.clone()],
                                                        );
                                                        test_block.extend([
                                                            generated.clone(),
                                                            apply(test_predecessor.clone(),
                                                                [relay.clone(), generated]),
                                                            apply(test_current.clone(),
                                                                [test_seed.clone(), relay]),
                                                        ]);
                                                    }
                                                    for terminal_level in 1..=test_index {
                                                        let relay = apply(
                                                            tower(terminal_level - 1),
                                                            [test_current.clone(), test_seed.clone()],
                                                        );
                                                        let generated = apply(
                                                            tower(test_index),
                                                            [test_current.clone(), relay.clone()],
                                                        );
                                                        test_block.extend([
                                                            generated.clone(),
                                                            apply(test_predecessor.clone(),
                                                                [relay, generated]),
                                                            apply(test_predecessor.clone(),
                                                                [test_seed.clone(), apply(
                                                                    tower(terminal_level - 1),
                                                                    [test_current.clone(), test_seed.clone()],
                                                                )]),
                                                        ]);
                                                    }
                                                    let test_cost = 8 * (test_depth + test_index) + 10;
                                                    let mut test_state = apply(
                                                        archive_active(test_index, test_current.clone()),
                                                        suffix.clone(),
                                                    );
                                                    for _ in 0..test_cost {
                                                        test_state = lo_step(&test_state)
                                                            .expect("screened target-active state remains reducible");
                                                    }
                                                    let active = archive_active_prefix(&test_state, 5)
                                                        .expect("indexed B-power transition reaches an active state");
                                                    let test_args = spine_arguments(&test_state);
                                                    assert!(test_args.ends_with(&suffix_refs),
                                                        "indexed B-power transition retains its caller suffix");
                                                    let test_arity = spine_arguments(
                                                        &archive_active(test_index, test_next.clone()),
                                                    ).len();
                                                    let test_history = &test_args[
                                                        test_arity..test_args.len() - suffix.len()
                                                    ];
                                                    let matched = active == (test_index, test_next.clone())
                                                        && test_history.len() == test_block.len()
                                                        && test_history.iter().zip(&test_block)
                                                            .all(|(actual, expected)| *actual == expected);
                                                    if matched {
                                                        matches += 1;
                                                    } else {
                                                        let entry = test_history.iter()
                                                            .zip(&test_block)
                                                            .position(|(actual, expected)| *actual != expected);
                                                        println!("archive_target_indexed_history_case_miss\tindex={test_index}\tdepth={test_depth}\tactive={:?}\thistory_len={}	expected_len={}	entry={entry:?}",
                                                            active.0,
                                                            test_history.len(),
                                                            test_block.len());
                                                        if let Some(entry) = entry {
                                                            let labels = [
                                                                ("frame", &test_frame),
                                                                ("current", &test_current),
                                                                ("next", &test_next),
                                                                ("indexed_seed", &test_seed),
                                                            ];
                                                            println!("archive_target_indexed_history_case_mismatch\tindex={test_index}\tdepth={test_depth}\tentry={entry}\tactual={}\texpected={}",
                                                                pretty_labeled(test_history[entry], &labels, 72),
                                                                pretty_labeled(&test_block[entry], &labels, 72));
                                                        }
                                                    }
                                                }
                                            }
                                            println!("archive_target_indexed_history_case_summary\tcases={cases}\tmatches={matches}");
                                            assert_eq!(matches, cases,
                                                "indexed B-power history candidate matches every bounded case");
                                            return;
                                        }
                                    }
                                    *history_delta_counts.entry(delta).or_default() += 1;
                                    tower_stack_transitions += 1;
                                } else {
                                    assert_eq!(depth, 1, "first target-active state is B applied to rest stack");
                                    if outer_level == 0 && target == 0 && levels.as_slice() == [0] {
                                        assert!(current_history.ends_with(entry_history.as_slice()),
                                            "first target-active B state retains the full zero-stack entry history");
                                        let delta = current_history.len() - entry_history.len();
                                        assert_eq!(delta, 6,
                                            "the concrete first-zero-to-B handoff prepends six history entries");
                                        let handoff_payload = archive_tower_stack(&[0], frame.clone());
                                        let handoff_seed = apply(tower(2), [handoff_payload.clone()]);
                                        let handoff_tail = apply(tower(0), [handoff_payload.clone(), handoff_seed.clone()]);
                                        let handoff_cell = apply(frame.clone(), [app(b(), frame.clone()), handoff_seed.clone()]);
                                        let handoff_next_cell = apply(frame.clone(), [app(b(), frame.clone()), handoff_cell.clone()]);
                                        let handoff_middle = apply(tower(1), [handoff_payload, handoff_cell.clone()]);
                                        let handoff_other = apply(frame.clone(), [handoff_seed.clone(), handoff_cell.clone()]);
                                        let handoff_branch = apply(frame.clone(), [handoff_cell, handoff_next_cell.clone()]);
                                        let expected_handoff_history = vec![
                                            handoff_seed,
                                            handoff_next_cell,
                                            handoff_branch,
                                            handoff_middle,
                                            handoff_other,
                                            handoff_tail,
                                        ];
                                        assert_eq!(
                                            &current_history[..delta],
                                            expected_handoff_history.as_slice(),
                                            "the six first-zero history entries match the exact Lean handoff block",
                                        );
                                        let handoff_labels = [
                                            ("frame", &frame),
                                            ("target_payload", &target_payload),
                                            ("rest_stack", &rest_stack),
                                        ];
                                        for (entry, term) in current_history[..delta].iter().enumerate() {
                                            println!("archive_counter_stack_selector_follow_on_first_zero_history\tentry={entry}\tterm={}",
                                                pretty_labeled(term, &handoff_labels, 48));
                                        }
                                    }
                                }
                                previous_tower_hit = Some((depth, offset, current_history));
                                if outer_level == 0 && target == 0 && levels.as_slice() == [0] {
                                    println!("archive_counter_stack_selector_follow_on_tower_stack_hit\toffset={offset}\tdepth={depth}\tleaves={}\thistory_len={}", leaves(&active_payload), args.len() - active_arity - suffix.len());
                                }
                            }
                        }
                        if !first_target_seen && active_index == target + 1 {
                            first_target_hits += 1;
                            first_target_seen = true;
                            let expected_offset = 15 + 4 * first_zero + rest_cost;
                            assert_eq!(offset, expected_offset,
                                "first-zero continuation cost depends only on prefix/rest lengths");
                            let payload_labels = [
                                ("frame", &frame),
                                ("seed", &seed),
                                ("rest_stack", &rest_stack),
                            ];
                            assert_eq!(active_payload, target_payload,
                                "first target-active payload outer={outer_level} target={target} levels={levels:?} rest={rest:?} active_rest={active_rest:?}: actual={}, expected={}",
                                pretty_labeled(&active_payload, &payload_labels, 12),
                                pretty_labeled(&target_payload, &payload_labels, 12));
                            let target_args = spine_arguments(&state);
                            let target_active_arity = spine_arguments(
                                &archive_active(active_index, active_payload.clone()),
                            ).len();
                            let target_history = target_args[
                                target_active_arity..target_args.len() - suffix.len()
                            ].iter().map(|term| (*term).clone()).collect::<Vec<_>>();
                            if mixed_zero_history_only {
                                assert!(target_history.ends_with(entry_history.as_slice()),
                                    "mixed callback preserves the complete entry history");
                                let delta = target_history.len() - entry_history.len();
                                let zero_records = rest.iter().filter(|level| **level == 0).count();
                                let positive_records = rest.iter().filter(|level| **level > 0).count();
                                let expected_delta = 6 + 3 * zero_records + positive_records
                                    + 2 * first_zero;
                                assert_eq!(delta, expected_delta,
                                    "mixed callback emits the predicted history block");
                                if first_zero == 0 {
                                    let callback_tail = &levels[1..];
                                    let callback_cost = 1 + callback_tail.iter()
                                        .map(|level| if *level == 0 { 7 } else { 2 })
                                        .sum::<usize>();
                                    assert_eq!(offset, 14 + callback_cost,
                                        "leading-zero handoff matches the recursive Lean callback cost");
                                }
                                println!("archive_mixed_zero_history_summary\tlevels={levels:?}\tcost={offset}\thistory_delta={delta}\tentry_history={}",
                                    entry_history.len());
                            }
                            if outer_level == 0 && target == 0
                                && matches!(levels.as_slice(), [0, 1, 0] | [1, 0, 1, 0] | [2, 0, 0, 1])
                            {
                                let labels = [
                                    ("frame", &frame),
                                    ("seed", &seed),
                                    ("rest_stack", &rest_stack),
                                ];
                                for (entry, term) in target_history.iter().enumerate() {
                                    println!("archive_mixed_zero_history\tlevels={levels:?}\tentry={entry}\tterm={}",
                                        pretty_labeled(term, &labels, 48));
                                }
                            }
                            if outer_level == 0 && target == 0 && first_zero == 0
                                && !rest.is_empty()
                                && rest.iter().all(|level| *level > 0)
                            {
                                assert!(target_history.ends_with(entry_history.as_slice()),
                                    "positive first-zero suffix handoff retains entry history");
                                let delta = target_history.len() - entry_history.len();
                                let handoff_stack = archive_tower_stack(&rest, frame.clone());
                                let handoff_payload = apply(tower(0), [handoff_stack.clone()]);
                                let handoff_seed = apply(tower(2), [handoff_payload.clone()]);
                                let handoff_tail = apply(tower(0), [handoff_payload.clone(), handoff_seed.clone()]);
                                let handoff_cell = apply(handoff_stack.clone(), [
                                    app(b(), handoff_stack.clone()), handoff_seed.clone(),
                                ]);
                                let handoff_next_cell = apply(handoff_stack.clone(), [
                                    app(b(), handoff_stack.clone()), handoff_cell.clone(),
                                ]);
                                let handoff_middle = apply(tower(1), [
                                    handoff_payload.clone(), handoff_cell.clone(),
                                ]);
                                let handoff_other = apply(handoff_stack.clone(), [
                                    handoff_seed.clone(), handoff_cell.clone(),
                                ]);
                                let handoff_branch = apply(handoff_stack.clone(), [
                                    handoff_cell.clone(), handoff_next_cell.clone(),
                                ]);
                                let mut expected_handoff_history = archive_tower_stack_history(
                                    &rest, &frame, &app(b(), handoff_stack.clone()),
                                );
                                expected_handoff_history.extend([
                                    handoff_seed.clone(),
                                    handoff_next_cell.clone(),
                                    handoff_branch,
                                    handoff_middle,
                                    handoff_other,
                                    handoff_tail,
                                ]);
                                assert_eq!(
                                    &target_history[..delta],
                                    expected_handoff_history.as_slice(),
                                    "positive-stack first-zero history matches the Lean handoff block",
                                );
                            }
                            if outer_level == 0 && target == 0
                                && levels.as_slice() == [0, 0]
                            {
                                assert!(target_history.ends_with(entry_history.as_slice()),
                                    "two-zero handoff retains the full counter-entry history");
                                let delta = target_history.len() - entry_history.len();
                                assert_eq!(delta, 9,
                                    "the contextual zero tail prepends nine exact records");
                                let handoff_stack = archive_tower_stack(&[0], frame.clone());
                                let handoff_payload = apply(tower(0), [handoff_stack.clone()]);
                                let handoff_seed = apply(tower(2), [handoff_payload.clone()]);
                                let handoff_tail = apply(tower(0), [handoff_payload, handoff_seed.clone()]);
                                let handoff_b = app(b(), handoff_stack.clone());
                                let zero_tail = archive_zero_iterator_tail(&frame, &handoff_b);
                                let zero_call = apply(frame.clone(), [handoff_b.clone(), zero_tail.clone()]);
                                let zero_branch = apply(handoff_stack.clone(), [zero_tail, zero_call.clone()]);
                                let handoff_cell = apply(handoff_stack.clone(), [handoff_b, handoff_seed.clone()]);
                                let handoff_next_cell = apply(handoff_stack.clone(), [
                                    app(b(), handoff_stack.clone()), handoff_cell.clone(),
                                ]);
                                let handoff_middle = apply(tower(1), [
                                    apply(tower(0), [handoff_stack.clone()]), handoff_cell.clone(),
                                ]);
                                let handoff_other = apply(handoff_stack.clone(), [
                                    handoff_seed.clone(), handoff_cell.clone(),
                                ]);
                                let handoff_branch = apply(handoff_stack, [
                                    handoff_cell, handoff_next_cell.clone(),
                                ]);
                                let expected_history = vec![
                                    app(b(), archive_tower_stack(&[0], frame.clone())),
                                    zero_call,
                                    zero_branch,
                                    handoff_seed,
                                    handoff_next_cell,
                                    handoff_branch,
                                    handoff_middle,
                                    handoff_other,
                                    handoff_tail,
                                ];
                                assert_eq!(
                                    &target_history[..delta],
                                    expected_history.as_slice(),
                                    "the two-zero history matches the exact Lean handoff block",
                                );
                            }
                            if outer_level == 0 && target == 0 && first_zero == 0
                                && !rest.is_empty()
                                && rest.iter().all(|level| *level == 0)
                            {
                                assert!(target_history.ends_with(entry_history.as_slice()),
                                    "all-zero tail handoff retains the full counter-entry history");
                                let delta = target_history.len() - entry_history.len();
                                assert_eq!(delta, 6 + 3 * rest.len(),
                                    "each post-zero zero layer adds three history records");
                                if levels.as_slice() == [0, 0, 0] {
                                    for (entry, term) in target_history[..delta].iter().enumerate() {
                                        println!("archive_three_zero_history_entry\tentry={entry}\tterm={}",
                                            pretty_labeled(term, &payload_labels, 48));
                                    }
                                }
                            }
                            if !unique_payloads.contains(&active_payload) {
                                let source_frame = archive_frame(outer_level + 1);
                                let source_step = app(Expr::S, source_frame.clone());
                                let target_step = app(Expr::S, frame.clone());
                                let zero_tail = archive_zero_iterator_tail(&target_step, &rest_stack);
                                let labels = [
                                    ("frame", &frame),
                                    ("source_frame", &source_frame),
                                    ("source_step", &source_step),
                                    ("target_step", &target_step),
                                    ("seed", &seed),
                                    ("rest_stack", &rest_stack),
                                    ("zero_tail", &zero_tail),
                                ];
                                println!("archive_counter_stack_selector_follow_on_payload\touter={outer_level}\ttarget={target}\tlevels={levels:?}\trest={rest:?}\tleaves={}\tspine={:?}\tshape={}",
                                    leaves(&active_payload),
                                    spine_arguments(&active_payload).iter().map(|arg| leaves(arg)).collect::<Vec<_>>(),
                                    pretty_labeled(&active_payload, &labels, 12));
                                unique_payloads.push(active_payload.clone());
                            }
                        }
                    }
                    if leaves(&state) >= 250_000 {
                        leaf_caps += 1;
                        break;
                    }
                }
                if !found && leaves(&state) < 250_000 {
                    step_caps += 1;
                }
                max_leaves = max_leaves.max(leaves(&state));
                cases += 1;
            }
        }
    }
    println!(
        "archive_counter_stack_selector_follow_on_summary\tcases={cases}\tscan_cap=512\tfirst_target_hits={first_target_hits}\tunique_payloads={}\ttower_stack_hits={tower_stack_hits}\ttower_stack_transitions={tower_stack_transitions}\thistory_delta_counts={history_delta_counts:?}\tentry_cost=15+4*j+sum(rest: zero=7,positive=2)\tcost_gap=8*(depth+target+1)+10+2*active_rest.length\thistory_delta=3*depth+3*target+7+active_rest.length\tcounter_bridge_hits={counter_bridge_hits}\tsame_stack_hits={same_stack_hits}\thorizon_misses={step_caps}\tleaf_caps={leaf_caps}\tmax_leaves={max_leaves}\tmarker=retained",
        unique_payloads.len()
    );
}

fn archive_counter_stack_first_zero_probe() {
    let marker = Expr::Var(99);
    let suffix = vec![Expr::Var(100), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut stacks = vec![Vec::new()];
    for first in 0..=4 {
        stacks.push(vec![first]);
        for second in 0..=4 {
            stacks.push(vec![first, second]);
            for third in 0..=4 {
                stacks.push(vec![first, second, third]);
            }
        }
    }
    let frame = archive_frame(2);
    let mut max_leaves = 0usize;
    for levels in &stacks {
        let seed = archive_tower_stack(levels, frame.clone());
        let mut state = apply(
            archive_active(2, archive_payload(1, 2, seed.clone())),
            suffix.clone(),
        );
        let expected_cost = match levels.iter().position(|level| *level == 0) {
            Some(first_zero) => 20 + 2 * first_zero,
            None => 18 + 2 * levels.len(),
        };
        for offset in 0..=expected_cost {
            if offset > 0 {
                if let Some((index, payload)) = archive_active_prefix(&state, 5) {
                    if index == 2 && payload == seed
                        && spine_arguments(&state).ends_with(&suffix_refs)
                    {
                        assert_eq!(offset, expected_cost, "target-1 cost for {levels:?}");
                        assert_eq!(occurrences(&state, 99), 1);
                        max_leaves = max_leaves.max(leaves(&state));
                        break;
                    }
                }
                assert!(offset < expected_cost, "missing endpoint for {levels:?}");
            }
            state = lo_step(&state).expect("target-1 stack path remains reducible");
            assert_eq!(occurrences(&state, 99), 1, "target-1 retains marker");
        }
        assert!(spine_arguments(&state).ends_with(&suffix_refs));
    }
    println!("archive_counter_stack_first_zero_summary\tcases={}\tstep_cap=26\tmax_leaves={max_leaves}\tmarker=retained", stacks.len());
}

/// Corroborate the first-zero stack's eleventh forced residual from the
/// constructive exact-path theorem. The sample is deliberately finite; the
/// quantified result is the Lean proof in B06ExactTenFollowup.lean.
fn archive_first_zero_eleventh_probe() {
    let tails = vec![vec![], vec![1], vec![2, 0], vec![0, 1]];
    let suffix = vec![Expr::Var(100), Expr::Var(99)];
    let mut cases = 0usize;
    let mut max_leaves = 0usize;
    for frame_level in 0..=2 {
        for tail in &tails {
            let frame = archive_frame(frame_level);
            let tail_stack = archive_tower_stack(tail, frame.clone());
            let mut levels = vec![0];
            levels.extend(tail.iter().copied());
            let payload = archive_tower_stack(&levels, frame);
            let x = app(tower(3), payload.clone());
            let middle = apply(
                tail_stack.clone(),
                [app(b(), tail_stack.clone()), x.clone()],
            );
            let y = apply(tower(1), [payload.clone(), x.clone()]);
            let tower2_middle = apply(tower(2), [payload.clone(), middle.clone()]);
            let tail_x_middle = apply(tail_stack.clone(), [x.clone(), middle.clone()]);
            let mut state = apply(
                archive_active(2, payload),
                suffix.clone(),
            );
            for offset in 1..=11 {
                state = lo_step(&state).expect("first-zero stack remains reducible");
                if offset == 10 {
                    let reduced_payload = app(
                        app(b(), tail_stack.clone()),
                        app(b(), tail_stack.clone()),
                    );
                    let expected = apply(
                        reduced_payload,
                        [middle.clone(), tower2_middle.clone(), tail_x_middle.clone(), y.clone()]
                            .into_iter()
                            .chain(suffix.clone()),
                    );
                    assert_eq!(state, expected, "tenth residual: frame={frame_level}, tail={tail:?}");
                }
                if offset == 11 {
                    let reduced_payload = app(
                        app(Expr::S, app(b(), tail_stack.clone())),
                        app(tail_stack.clone(), app(b(), tail_stack.clone())),
                    );
                    let expected = apply(
                        reduced_payload,
                        [middle.clone(), tower2_middle.clone(), tail_x_middle.clone(), y.clone()]
                            .into_iter()
                            .chain(suffix.clone()),
                    );
                    assert_eq!(state, expected, "eleventh residual: frame={frame_level}, tail={tail:?}");
                    let endpoint_head_arg = app(b(), tail_stack.clone());
                    assert_eq!(spine_arguments(&state)[0], &endpoint_head_arg);
                    assert_ne!(spine_arguments(&state)[0], &Expr::S);
                    assert!(spine_arguments(&state).ends_with(
                        &suffix.iter().collect::<Vec<_>>()
                    ));
                    max_leaves = max_leaves.max(leaves(&state));
                }
            }
            cases += 1;
        }
    }
    println!(
        "archive_first_zero_eleventh_summary\tcases={cases}\tframes=0..2\ttails=4\tsteps=11\tmax_leaves={max_leaves}\tsuffix=preserved"
    );
}

/// Bounded replay of the positive two-level exact-eleventh residual. The
/// quantified path and counter exclusion are proved in Lean; this checks the
/// term equations in small parameter cases only.
fn archive_positive_twolevel_eighteenth_boundary_probe() {
    let suffix = vec![Expr::Var(100), Expr::Var(99)];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut cases = 0usize;
    let mut max_leaves = 0usize;
    let mut fourteenth_addresses = BTreeMap::<String, usize>::new();
    let mut fifteenth_addresses = BTreeMap::<String, usize>::new();
    let mut sixteenth_addresses = BTreeMap::<String, usize>::new();
    let mut seventeenth_addresses = BTreeMap::<String, usize>::new();
    let mut eighteenth_addresses = BTreeMap::<String, usize>::new();
    for frame_level in 0..=2 {
        for predecessor in 0..=2 {
            for tail_level in 0..=2 {
                let frame = archive_frame(frame_level);
                let tail_stack = archive_tower_stack(&[tail_level + 1], frame.clone());
                let payload = archive_tower_stack(
                    &[predecessor + 1, tail_level + 1],
                    frame.clone(),
                );
                let x = app(tower(3), payload.clone());
                let q = apply(tower(tail_level), [archive_frame(frame_level), x.clone()]);
                let z = apply(
                    tower(predecessor),
                    [tail_stack.clone(), x.clone()],
                );
                let y = apply(tower(1), [payload.clone(), x.clone()]);
                let bx = app(b(), x.clone());
                let a = if frame_level == 0 {
                    app(tower(1), x.clone())
                } else {
                    app(tower(frame_level + 1), x.clone())
                };
                let mut state = apply(archive_active(2, payload.clone()), suffix.clone());
                for offset in 1..=18 {
                    let (next, address) = lo_step_with_address(&state)
                        .expect("positive two-level path remains reducible");
                    state = next;
                    if offset == 10 {
                        let expected = if frame_level == 0 {
                            let head = apply(bx.clone(), [a.clone()]);
                            let relay = apply(
                                x.clone(),
                                [app(b(), x.clone()), a.clone()],
                            );
                            apply(
                                head,
                                [relay, q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        } else {
                            let head = app(
                                app(Expr::S, payload.clone()),
                                app(tower(2), payload.clone()),
                            );
                            let rest = apply(
                                tower(frame_level - 1),
                                [x.clone(), a.clone()],
                            );
                            apply(
                                head,
                                [a.clone(), rest, q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        };
                        assert_eq!(state, expected, "tenth residual: frame={frame_level}, predecessor={predecessor}, tail={tail_level}");
                    }
                    if offset == 11 {
                        let expected = if frame_level == 0 {
                            let head = app(
                                app(Expr::S, a.clone()),
                                app(x.clone(), a.clone()),
                            );
                            let relay = apply(
                                x.clone(),
                                [app(b(), x.clone()), a.clone()],
                            );
                            apply(
                                head,
                                [relay, q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        } else {
                            let head = apply(
                                payload.clone(),
                                [a.clone(), apply(tower(2), [payload.clone(), a.clone()])],
                            );
                            let rest = apply(
                                tower(frame_level - 1),
                                [x.clone(), a.clone()],
                            );
                            apply(
                                head,
                                [rest, q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        };
                        assert_eq!(state, expected, "eleventh residual: frame={frame_level}, predecessor={predecessor}, tail={tail_level}");
                        assert!(spine_arguments(&state).ends_with(&suffix_refs));
                        if frame_level == 0 {
                            assert_ne!(spine_arguments(&state)[0], &Expr::S);
                        } else {
                            assert_eq!(spine_arguments(&state)[0], &Expr::S);
                            assert_eq!(spine_arguments(&state)[1], &tower(predecessor));
                        }
                        max_leaves = max_leaves.max(leaves(&state));
                    }
                    if offset == 12 {
                        assert!(spine_arguments(&state).ends_with(&suffix_refs));
                        let expected = if frame_level == 0 {
                            let a = app(tower(1), x.clone());
                            let b = app(x.clone(), a.clone());
                            let c = apply(
                                x.clone(),
                                [bx.clone(), a.clone()],
                            );
                            apply(
                                app(app(a, c.clone()), app(b, c)),
                                [q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        } else {
                            let a = app(tower(frame_level + 1), x.clone());
                            let b = apply(
                                tower(2),
                                [payload.clone(), a.clone()],
                            );
                            let c = apply(
                                tower(frame_level - 1),
                                [x.clone(), a.clone()],
                            );
                            let next_head = app(
                                app(Expr::S, tail_stack.clone()),
                                app(tower(predecessor), tail_stack.clone()),
                            );
                            apply(
                                next_head,
                                [a, b, c, q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        };
                        assert_eq!(state, expected, "twelfth residual: frame={frame_level}, predecessor={predecessor}, tail={tail_level}");
                        let expected_address = if frame_level == 0 {
                            "LLLLL"
                        } else {
                            "LLLLLLLL"
                        };
                        assert_eq!(address, expected_address);
                        max_leaves = max_leaves.max(leaves(&state));
                    }
                    if offset == 13 {
                        let expected = if frame_level == 0 {
                            let a = app(tower(1), x.clone());
                            let c = apply(
                                x.clone(),
                                [bx.clone(), a.clone()],
                            );
                            let b = app(x.clone(), a);
                            let next_head = app(
                                app(Expr::S, x.clone()),
                                app(tower(0), x.clone()),
                            );
                            apply(
                                next_head,
                                [c.clone(), app(b, c), q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        } else {
                            let a = app(tower(frame_level + 1), x.clone());
                            let u = app(tower(predecessor), tail_stack.clone());
                            let b = apply(tower(2), [payload.clone(), a.clone()]);
                            let c = apply(tower(frame_level - 1), [x.clone(), a.clone()]);
                            let next_head = app(
                                app(tail_stack.clone(), a.clone()),
                                app(u, a),
                            );
                            apply(
                                next_head,
                                [b, c, q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        };
                        assert_eq!(state, expected, "thirteenth residual: frame={frame_level}, predecessor={predecessor}, tail={tail_level}");
                        assert!(spine_arguments(&state).ends_with(&suffix_refs));
                        max_leaves = max_leaves.max(leaves(&state));
                    }
                    if offset == 14 {
                        let expected = if frame_level == 0 {
                            let a = app(tower(1), x.clone());
                            let b = app(x.clone(), a.clone());
                            let c = apply(x.clone(), [bx.clone(), a]);
                            let next_head = app(
                                app(x.clone(), c.clone()),
                                app(app(tower(0), x.clone()), c),
                            );
                            apply(
                                next_head,
                                [app(b, apply(x.clone(), [bx.clone(), app(tower(1), x.clone())])), q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        } else {
                            let a = app(tower(frame_level + 1), x.clone());
                            let u = app(tower(predecessor), tail_stack.clone());
                            let b = apply(tower(2), [payload.clone(), a.clone()]);
                            let c = apply(tower(frame_level - 1), [x.clone(), a.clone()]);
                            let next_head = app(
                                app(Expr::S, frame.clone()),
                                app(tower(tail_level), frame.clone()),
                            );
                            apply(
                                next_head,
                                [a, app(u.clone(), app(tower(frame_level + 1), x.clone())), b, c, q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        };
                        assert_eq!(state, expected, "fourteenth residual: frame={frame_level}, predecessor={predecessor}, tail={tail_level}");
                        assert!(spine_arguments(&state).ends_with(&suffix_refs));
                        *fourteenth_addresses.entry(address.clone()).or_default() += 1;
                        max_leaves = max_leaves.max(leaves(&state));
                    }
                    if offset == 15 {
                        let expected = if frame_level == 0 {
                            let a = app(tower(1), x.clone());
                            let b = app(x.clone(), a.clone());
                            let c = apply(x.clone(), [bx.clone(), a]);
                            let old_c = app(app(tower(0), x.clone()), c.clone());
                            let next_head = app(
                                app(Expr::S, payload.clone()),
                                app(tower(2), payload.clone()),
                            );
                            apply(
                                next_head,
                                [c.clone(), old_c, app(b.clone(), c), q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        } else {
                            let a = app(tower(frame_level + 1), x.clone());
                            let u = app(tower(predecessor), tail_stack.clone());
                            let b = apply(tower(2), [payload.clone(), a.clone()]);
                            let c = apply(tower(frame_level - 1), [x.clone(), a.clone()]);
                            let next_head = app(
                                app(frame.clone(), a.clone()),
                                apply(tower(tail_level), [frame.clone(), a.clone()]),
                            );
                            apply(
                                next_head,
                                [app(u, a), b, c, q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        };
                        assert_eq!(state, expected, "fifteenth residual: frame={frame_level}, predecessor={predecessor}, tail={tail_level}");
                        assert!(spine_arguments(&state).ends_with(&suffix_refs));
                        *fifteenth_addresses.entry(address.clone()).or_default() += 1;
                        max_leaves = max_leaves.max(leaves(&state));
                    }
                    if offset == 16 {
                        let expected = if frame_level == 0 {
                            let a = app(tower(1), x.clone());
                            let b = app(x.clone(), a.clone());
                            let c = apply(x.clone(), [bx.clone(), a]);
                            let old_c = app(app(tower(0), x.clone()), c.clone());
                            let b_c = app(b, c.clone());
                            let next_head = app(
                                app(payload.clone(), c.clone()),
                                app(app(tower(2), payload.clone()), c),
                            );
                            apply(
                                next_head,
                                [old_c, b_c, q.clone(), z.clone(), y.clone()]
                                    .into_iter()
                                    .chain(suffix.clone()),
                            )
                        } else {
                            let a = app(tower(frame_level + 1), x.clone());
                            let u = app(tower(predecessor), tail_stack.clone());
                            let b = apply(tower(2), [payload.clone(), a.clone()]);
                            let c = apply(tower(frame_level - 1), [x.clone(), a.clone()]);
                            let next_head = app(
                                app(tower(frame_level), a.clone()),
                                app(tower(frame_level + 1), a.clone()),
                            );
                            apply(
                                next_head,
                                [
                                    app(app(tower(tail_level), frame.clone()), a.clone()),
                                    app(u.clone(), a),
                                    b,
                                    c,
                                    q.clone(),
                                    z.clone(),
                                    y.clone(),
                                ]
                                .into_iter()
                                .chain(suffix.clone()),
                            )
                        };
                        if state != expected {
                            let got = spine_arguments(&state);
                            let want = spine_arguments(&expected);
                            println!("step16 mismatch frame={frame_level} predecessor={predecessor} tail={tail_level}; arg-count {} vs {}; equal-prefix {:?}; address={address}", got.len(), want.len(), got.iter().zip(want.iter()).map(|(a,b)| *a == *b).take(12).collect::<Vec<_>>());
                            panic!("sixteenth residual mismatch");
                        }
                        assert!(spine_arguments(&state).ends_with(&suffix_refs));
                        *sixteenth_addresses.entry(address.clone()).or_default() += 1;
                        max_leaves = max_leaves.max(leaves(&state));
                    }
                    if offset == 17 {
                        *seventeenth_addresses.entry(address.clone()).or_default() += 1;
                    }
                    if offset == 18 {
                        *eighteenth_addresses.entry(address.clone()).or_default() += 1;
                        if frame_level > 0 {
                            let a = app(tower(frame_level + 1), x.clone());
                            let seed = app(tower(frame_level + 1), a.clone());
                            let next_head = app(
                                app(a.clone(), seed.clone()),
                                app(app(tower(frame_level - 1), a.clone()), seed),
                            );
                            let u = app(tower(predecessor), tail_stack.clone());
                            let b = apply(tower(2), [payload.clone(), a.clone()]);
                            let c = apply(tower(frame_level - 1), [x.clone(), a.clone()]);
                            let expected = apply(
                                next_head,
                                [
                                    app(app(tower(tail_level), frame.clone()), a.clone()),
                                    app(u, a),
                                    b,
                                    c,
                                    q.clone(),
                                    z.clone(),
                                    y.clone(),
                                ]
                                .into_iter()
                                .chain(suffix.clone()),
                            );
                            assert_eq!(state, expected, "eighteenth residual: frame={frame_level}, predecessor={predecessor}, tail={tail_level}");
                            assert!(spine_arguments(&state).ends_with(&suffix_refs));
                        }
                        max_leaves = max_leaves.max(leaves(&state));
                    }
                }
                cases += 1;
            }
        }
    }
    println!(
        "archive_positive_twolevel_eighteenth_boundary_summary\tcases={cases}\tframes=0..2\tpredecessors=0..2\ttail_levels=0..2\texact_residuals_through=18-positive-frames\tstep15_addresses={fifteenth_addresses:?}\tstep16_addresses={sixteenth_addresses:?}\tstep17_addresses={seventeenth_addresses:?}\tstep18_addresses={eighteenth_addresses:?}\tmax_leaves={max_leaves}\tsuffix=preserved"
    );
}

/// Bounded corroboration of the exact 27-step active positive-stack re-entry
/// proved in B06ExactTenFollowup.lean. The sample grid does not extend the
/// quantified theorem or establish repeated stack growth.
fn archive_positive_twolevel_stack_reentry_27_probe() {
    let suffix = vec![Expr::Var(100), Expr::Var(99)];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut cases = 0usize;
    let mut max_leaves = 0usize;
    let mut address_counts = BTreeMap::<String, usize>::new();
    for predecessor in 0..=2 {
        for tail_level in 0..=2 {
            let frame = archive_frame(2);
            let levels = [predecessor + 1, tail_level + 1];
            let payload = archive_tower_stack(&levels, frame.clone());
            let x = app(tower(3), payload.clone());
            let a = app(tower(3), x.clone());
            let seed = app(tower(3), a.clone());
            let tail_stack = archive_tower_stack(&[tail_level + 1], frame.clone());
            let branch_suffix = vec![
                apply(tower(1), [a.clone(), seed.clone()]),
                apply(tower(tail_level), [frame.clone(), a.clone()]),
                apply(tower(predecessor), [tail_stack.clone(), a.clone()]),
                apply(tower(2), [payload.clone(), a.clone()]),
                apply(tower(1), [x.clone(), a.clone()]),
                apply(tower(tail_level), [frame.clone(), x.clone()]),
                apply(tower(predecessor), [tail_stack, x.clone()]),
                apply(tower(1), [payload.clone(), x.clone()]),
            ];
            let x_record = apply(tower(2), [x, seed.clone()]);
            let payload_record = apply(tower(2), [payload, seed.clone()]);
            let mut expected_suffix = archive_tower_stack_history(&levels, &frame, &seed);
            expected_suffix.push(payload_record);
            expected_suffix.push(x_record);
            expected_suffix.extend(branch_suffix);
            expected_suffix.extend(suffix.clone());

            let expected_payload = archive_tower_stack(
                &[3, 3, 3, predecessor + 1, tail_level + 1],
                frame,
            );
            let expected = apply(
                archive_active(2, expected_payload),
                expected_suffix,
            );
            let mut state = apply(
                archive_active(2, archive_tower_stack(&levels, archive_frame(2))),
                suffix.clone(),
            );
            for step in 1..=27 {
                let (next, address) =
                    lo_step_with_address(&state).expect("27-step re-entry stays reducible");
                *address_counts.entry(address).or_default() += 1;
                state = next;
                assert_eq!(occurrences(&state, 99), 1, "caller marker is retained");
                assert!(leaves(&state) < 250_000, "bounded leaf guard exceeded");
                if step == 27 {
                    assert_eq!(state, expected, "step-27 active-stack endpoint mismatch");
                    assert!(spine_arguments(&state).ends_with(&suffix_refs));
                }
            }
            max_leaves = max_leaves.max(leaves(&state));
            cases += 1;
        }
    }
    println!(
        "archive_positive_twolevel_stack_reentry_27_summary\tcases={cases}\tpredecessors=0..2\ttail_levels=0..2\tsteps=27\tmax_leaves={max_leaves}\taddress_counts={address_counts:?}\tsuffix=preserved"
    );
}

/// Bounded corroboration of the exact arbitrary-round extension of the
/// positive two-level re-entry theorem. Checks each active stack boundary,
/// complete history, and caller suffix for rounds 0..=3.
fn archive_positive_twolevel_iterated_reentry_probe() {
    let suffix = vec![Expr::Var(100), Expr::Var(99)];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut cases = 0usize;
    let mut max_leaves = 0usize;
    let mut observed_steps = Vec::new();
    let mut first_counter_shape_hits = Vec::new();
    for predecessor in 0..=2 {
        for tail_level in 0..=2 {
            let frame = archive_frame(2);
            let initial_levels = [predecessor + 1, tail_level + 1];
            let initial_payload = archive_tower_stack(&initial_levels, frame.clone());
            let x = app(tower(3), initial_payload.clone());
            let a = app(tower(3), x.clone());
            let seed = app(tower(3), a.clone());
            let tail_stack = archive_tower_stack(&[tail_level + 1], frame.clone());
            let branch_suffix = vec![
                apply(tower(1), [a.clone(), seed.clone()]),
                apply(tower(tail_level), [frame.clone(), a.clone()]),
                apply(tower(predecessor), [tail_stack.clone(), a.clone()]),
                apply(tower(2), [initial_payload.clone(), a.clone()]),
                apply(tower(1), [x.clone(), a.clone()]),
                apply(tower(tail_level), [frame.clone(), x.clone()]),
                apply(tower(predecessor), [tail_stack, x.clone()]),
                apply(tower(1), [initial_payload.clone(), x.clone()]),
            ];
            let mut history = archive_tower_stack_history(&initial_levels, &frame, &seed);
            history.push(apply(tower(2), [initial_payload.clone(), seed.clone()]));
            history.push(apply(tower(2), [x.clone(), seed.clone()]));
            history.extend(branch_suffix);
            history.extend(suffix.clone());

            let mut state = apply(
                archive_active(2, archive_tower_stack(&initial_levels, frame.clone())),
                suffix.clone(),
            );
            let mut total_steps = 0usize;
            for step in 1..=27 {
                state = lo_step_with_address(&state)
                    .expect("first 27-step re-entry stays reducible")
                    .0;
                total_steps += 1;
                assert_eq!(occurrences(&state, 99), 1);
                assert!(leaves(&state) < 250_000);
                if first_counter_shape_hits.is_empty() {
                    if let Some((count, frame_level)) =
                        archive_active_payload_counter_shape(&state, 12)
                    {
                        first_counter_shape_hits.push(format!(
                            "predecessor={predecessor},tail={tail_level},step={total_steps},count={count},frame={frame_level},leaves={}",
                            leaves(&state)
                        ));
                    }
                }
                if step == 27 {
                    let levels = [3, 3, 3, predecessor + 1, tail_level + 1];
                    let expected = apply(
                        archive_active(2, archive_tower_stack(&levels, frame.clone())),
                        history.clone(),
                    );
                    assert_eq!(state, expected, "step-27 boundary mismatch");
                    assert!(spine_arguments(&state).ends_with(&suffix_refs));
                }
            }
            let mut levels = vec![3, 3, 3, predecessor + 1, tail_level + 1];
            for round in 0..=3 {
                let expected_total_steps = 27 + round * round + 12 * round;
                assert_eq!(total_steps, expected_total_steps);
                observed_steps.push(expected_total_steps);
                let expected = apply(
                    archive_active(2, archive_tower_stack(&levels, frame.clone())),
                    history.clone(),
                );
                assert_eq!(state, expected, "iterated boundary mismatch at round {round}");
                assert_eq!(occurrences(&state, 99), 1);
                assert!(spine_arguments(&state).ends_with(&suffix_refs));
                max_leaves = max_leaves.max(leaves(&state));
                if round == 3 {
                    break;
                }
                let current_payload = archive_tower_stack(&levels, frame.clone());
                let next_payload = app(tower(3), current_payload.clone());
                let generated = apply(
                    tower(1),
                    [current_payload.clone(), next_payload.clone()],
                );
                let mut next_history =
                    archive_tower_stack_history(&levels, &frame, &next_payload);
                next_history.push(generated);
                next_history.extend(history);
                history = next_history;
                let round_cost = 2 * levels.len() + 3;
                for _ in 0..round_cost {
                    state = lo_step_with_address(&state)
                        .expect("iterated positive-stack round stays reducible")
                        .0;
                    total_steps += 1;
                    assert_eq!(occurrences(&state, 99), 1);
                    assert!(leaves(&state) < 250_000);
                    if first_counter_shape_hits.is_empty() {
                        if let Some((count, frame_level)) =
                            archive_active_payload_counter_shape(&state, 12)
                        {
                            first_counter_shape_hits.push(format!(
                                "predecessor={predecessor},tail={tail_level},step={total_steps},count={count},frame={frame_level},leaves={}",
                                leaves(&state)
                            ));
                        }
                    }
                }
                levels.insert(0, 3);
            }
            cases += 1;
        }
    }
    assert!(
        first_counter_shape_hits.is_empty(),
        "unexpected active payload-counter shape on the sampled orbit"
    );
    println!(
        "archive_positive_twolevel_iterated_reentry_summary\tcases={cases}\trounds=0..3\tsteps={observed_steps:?}\tmax_leaves={max_leaves}\tactive_counter_shape_scan_levels=0..12\tfirst_active_counter_shape_hit={first_counter_shape_hits:?}\tsuffix=preserved"
    );
}

/// Replay the formally generalized first-zero re-entry for several positive
/// payload counts over every bounded stack containing a zero layer.
fn archive_counter_stack_first_zero_counts_probe() {
    let marker = Expr::Var(99);
    let suffix = vec![Expr::Var(100), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut stacks = vec![Vec::new()];
    for first in 0..=4 {
        stacks.push(vec![first]);
        for second in 0..=4 {
            stacks.push(vec![first, second]);
            for third in 0..=4 {
                stacks.push(vec![first, second, third]);
            }
        }
    }
    let frame = archive_frame(2);
    let mut cases = 0usize;
    let mut max_leaves = 0usize;
    for levels in stacks.iter().filter(|levels| levels.contains(&0)) {
        let first_zero = levels.iter().position(|level| *level == 0).unwrap();
        let seed = archive_tower_stack(levels, frame.clone());
        for count_minus_one in 0..=4 {
            let expected_cost = 6 * count_minus_one + 20 + 2 * first_zero;
            let mut state = apply(
                archive_active(2, archive_payload(count_minus_one + 1, 2, seed.clone())),
                suffix.clone(),
            );
            for offset in 0..expected_cost {
                if let Some((index, payload)) = archive_active_prefix(&state, 5) {
                    assert!(
                        index != 2 || payload != seed
                            || !spine_arguments(&state).ends_with(&suffix_refs),
                        "first-zero endpoint occurred early: count={count_minus_one}, levels={levels:?}, offset={offset}"
                    );
                }
                state = lo_step(&state).expect("positive counter branch remains reducible");
                assert_eq!(occurrences(&state, 99), 1, "first-zero branch retains marker");
            }
            let (index, payload) = archive_active_prefix(&state, 5)
                .expect("generalized first-zero endpoint is an active state");
            assert_eq!(index, 2);
            assert_eq!(payload, seed, "first-zero endpoint preserves complete stack");
            assert!(spine_arguments(&state).ends_with(&suffix_refs));
            assert_eq!(occurrences(&state, 99), 1);
            max_leaves = max_leaves.max(leaves(&state));
            cases += 1;
        }
    }
    println!("archive_counter_stack_first_zero_counts_summary\tcases={cases}\tcounts=1..5\tmax_leaves={max_leaves}\tmarker=retained");
}

/// Extend the zero-layer screen for targets other than one, searching parsed
/// active stack states while keeping the leaf guard and classifying the stop.
fn archive_counter_stack_zero_target_delayed_probe() {
    let marker = Expr::Var(99);
    let suffix = vec![Expr::Var(100), marker.clone()];
    let suffix_refs = suffix.iter().collect::<Vec<_>>();
    let mut stack_shapes = vec![Vec::new()];
    for first in 0..=4 {
        stack_shapes.push(vec![first]);
        for second in 0..=4 {
            stack_shapes.push(vec![first, second]);
            for third in 0..=4 {
                stack_shapes.push(vec![first, second, third]);
            }
        }
    }
    let tails = [vec![0], vec![1, 0], vec![3, 0], vec![0, 3], vec![1, 0, 2]];
    let mut cases = 0usize;
    let mut hits = 0usize;
    let mut capped = 0usize;
    let mut max_leaves = 0usize;
    for target in [0usize, 2, 3] {
        let frame = archive_frame(target + 1);
        for tail in &tails {
            let seed = archive_tower_stack(tail, frame.clone());
            let mut state = apply(
                archive_active(2, archive_payload(1, 2, seed)),
                suffix.clone(),
            );
            let mut found = None;
            let mut stop = "step_cap";
            let mut stopped_at = 0usize;
            for offset in 0..=2_000 {
                stopped_at = offset;
                if offset > 0 {
                    if let Some((index, payload)) = archive_active_prefix(&state, 8) {
                        if index == target + 1 {
                            if let Some(levels) = stack_shapes.iter().find(|levels| {
                                payload == archive_tower_stack(
                                    levels,
                                    archive_frame(target + 1),
                                )
                            }) {
                                if spine_arguments(&state).ends_with(&suffix_refs) {
                                    found = Some((offset, levels.clone(), leaves(&state)));
                                    break;
                                }
                            }
                        }
                    }
                }
                if leaves(&state) >= 250_000 {
                    stop = "leaf_cap";
                    capped += 1;
                    break;
                }
                if offset == 2_000 {
                    break;
                }
                match lo_step(&state) {
                    Some(next) => state = next,
                    None => {
                        stop = "normal_form";
                        break;
                    }
                }
                assert_eq!(occurrences(&state, 99), 1, "zero target retains marker");
            }
            max_leaves = max_leaves.max(leaves(&state));
            assert_eq!(occurrences(&state, 99), 1, "zero target endpoint retains marker");
            if let Some((offset, levels, size)) = found {
                println!("archive_counter_stack_zero_target_delayed_hit\ttarget={target}\ttail={tail:?}\tsteps={offset}\tlevels={levels:?}\tleaves={size}");
                hits += 1;
            } else {
                let parsed = archive_active_prefix(&state, 8)
                    .map(|(index, payload)| format!("{index}:{}", bounded_spine_operand_signature(&payload)))
                    .unwrap_or_else(|| "none".to_string());
                println!("archive_counter_stack_zero_target_delayed_miss\ttarget={target}\ttail={tail:?}\tsteps={stopped_at}\tstop={stop}\tactive={parsed}\tleaves={}", leaves(&state));
            }
            cases += 1;
        }
    }
    println!("archive_counter_stack_zero_target_delayed_summary\tcases={cases}\thits={hits}\tleaf_caps={capped}\tmax_leaves={max_leaves}\tmarker=retained");
}

fn archive_stack_counter_bridge_probe() {
    let marker = Expr::Var(94);
    let suffix = vec![marker.clone()];
    let frame = archive_frame(2);
    let stack_levels = vec![3usize];
    let mut candidates = Vec::new();
    for reset_level in 0..=3 {
        let base = app(tower(reset_level + 1), app(Expr::S, frame.clone()));
        let step = app(Expr::S, frame.clone());
        for levels in [vec![3usize], vec![1usize, 2]] {
            let seed = archive_tower_stack(&levels, base.clone());
            let b_seed = archive_zero_iterator_tail(&step, &seed);
            for counter in 0..=3 {
                for (phase, phase_seed) in [("A", seed.clone()), ("B", b_seed.clone())] {
                    candidates.push((
                        format!("reset={reset_level},levels={levels:?},counter={counter},phase={phase}"),
                        archive_active(2, archive_payload(counter, 2, phase_seed)),
                    ));
                }
            }
        }
    }

    let start = apply(
        archive_active(2, archive_tower_stack(&stack_levels, frame)),
        suffix,
    );
    let mut state = start;
    let mut hit = None;
    let mut scanned = 0usize;
    let mut leaf_cap_hit = false;
    let cap = 600usize;
    for offset in 0..=cap {
        if spine_arguments(&state).last().copied() == Some(&marker) {
            if let Some((label, _)) = candidates
                .iter()
                .find(|(_, candidate)| has_active_prefix_with_marker(&state, candidate, &marker))
            {
                hit = Some((offset, label.clone()));
                break;
            }
        }
        if offset == cap {
            break;
        }
        state = lo_step(&state).expect("target stack-growth term remains reducible");
        scanned += 1;
        assert_eq!(occurrences(&state, 94), 1, "bridge scan retained marker");
        if leaves(&state) >= 250_000 {
            leaf_cap_hit = true;
            break;
        }
    }
    if let Some((offset, label)) = hit {
        println!("archive_stack_counter_bridge_hit\tsteps={offset}\t{label}\tcandidates={}", candidates.len());
    } else {
        println!("archive_stack_counter_bridge_no_hit\tsteps_scanned={scanned}\tcandidates={}	leaf_cap_hit={leaf_cap_hit}	leaves={}	marker=retained", candidates.len(), leaves(&state));
    }
}

/// Search for a decoded payload-counter bridge from positive stack states
/// produced by the cross-target branch, using target-matched active labels.
fn archive_counter_stack_cross_target_bridge_probe() {
    let marker = Expr::Var(92);
    let suffix = vec![marker.clone()];
    let tails = [vec![], vec![1], vec![2], vec![1, 2]];
    let candidate_levels = [vec![], vec![3], vec![1, 2]];
    let mut cases = 0usize;
    let mut hits = 0usize;
    let mut capped = 0usize;
    let mut max_leaves = 0usize;
    for target in 0..=3 {
        let frame = archive_frame(target + 1);
        let candidate_labels = if target + 1 == 2 { vec![2] } else { vec![target + 1, 2] };
        let mut candidates = Vec::new();
        for candidate_label in candidate_labels {
            let candidate_frame = archive_frame(candidate_label);
            let step = app(Expr::S, candidate_frame.clone());
            for reset in 0..=3 {
                let archived = app(tower(reset + 1), app(Expr::S, candidate_frame.clone()));
                for levels in &candidate_levels {
                    let seed = archive_tower_stack(levels, archived.clone());
                    let b_seed = archive_zero_iterator_tail(&step, &seed);
                    for count in 0..=3 {
                        for (phase, phase_seed) in [("A", seed.clone()), ("B", b_seed.clone())] {
                            candidates.push((
                                format!("target={target},active={candidate_label},reset={reset},levels={levels:?},count={count},phase={phase}"),
                                archive_active(candidate_label, archive_payload(count, candidate_label, phase_seed)),
                            ));
                        }
                    }
                }
            }
        }
        for tail in &tails {
            let mut stack_levels = vec![3];
            stack_levels.extend(tail);
            let start_payload = archive_tower_stack(&stack_levels, frame.clone());
            let mut state = apply(archive_active(target + 1, start_payload), suffix.clone());
            let mut hit = None;
            let mut scanned = 0usize;
            for offset in 0..=600 {
                if spine_arguments(&state).last().copied() == Some(&marker) {
                    if let Some((label, _)) = candidates.iter().find(|(_, candidate)| {
                        has_active_prefix_with_marker(&state, candidate, &marker)
                    }) {
                        hit = Some((offset, label.clone()));
                        break;
                    }
                }
                if offset == 600 || leaves(&state) >= 250_000 {
                    if leaves(&state) >= 250_000 { capped += 1; }
                    break;
                }
                state = lo_step(&state).expect("cross-target bridge scan remains reducible");
                scanned += 1;
                assert_eq!(occurrences(&state, 92), 1, "bridge scan retains marker");
            }
            max_leaves = max_leaves.max(leaves(&state));
            if let Some((offset, label)) = hit {
                println!("archive_counter_stack_cross_target_bridge_hit\\ttarget={target}\\ttail={tail:?}\\tsteps={offset}\\t{label}\\tcandidates={}", candidates.len());
                hits += 1;
            } else {
                println!("archive_counter_stack_cross_target_bridge_miss\\ttarget={target}\\ttail={tail:?}\\tsteps={scanned}\\tcandidates={}\\tleaves={}\\tmarker=retained", candidates.len(), leaves(&state));
            }
            cases += 1;
        }
    }
    println!("archive_counter_stack_cross_target_bridge_summary\\tcases={cases}\\thits={hits}\\tleaf_caps={capped}\\tmax_leaves={max_leaves}\\tmarker=retained");
}

fn archive_mixed_control_probe() {
    let marker = Expr::Var(93);
    let mut positive_decrements = 0usize;
    for m in 0..=2 {
        for target in 0..=2 {
            let seed = archive_frame(target + 1);
            for k in 1..=3 {
                let input = apply(
                    archive_active(m + 1, archive_payload(k + 1, m + 1, seed.clone())),
                    [marker.clone()],
                );
                let mut expected_history = archive_positive_payload_history(m, k, &seed);
                expected_history.push(marker.clone());
                let expected = apply(
                    archive_active(m + 1, archive_payload(k, m + 1, seed.clone())),
                    expected_history,
                );
                assert_eq!(
                    reduce_exactly(input, 6),
                    expected,
                    "mixed counter positive decrement m={m} target={target} k={k}"
                );
                positive_decrements += 1;
            }
        }
    }

    let mut zero_reentries = 0usize;
    let mut stack_growths = 0usize;
    for (m, target) in [(0usize, 0usize), (1, 2), (2, 1)] {
        let seed = archive_frame(target + 1);
        let mut branch_history = vec![app(
            app(tower(m), seed.clone()),
            app(tower(m + 2), seed.clone()),
        )];
        branch_history.extend(archive_two_frame_cycle_history(m, m + 1, target));
        branch_history.extend(archive_positive_payload_history(m, 0, &seed));
        let suffix = vec![marker.clone(), Expr::Var(94)];
        let mut expected_args = branch_history.clone();
        expected_args.extend(suffix.clone());
        let first_stack = archive_tower_stack(&[m + 2], seed.clone());
        let start = apply(
            archive_active(m + 1, archive_payload(1, m + 1, seed.clone())),
            suffix,
        );
        let expected_branch = apply(
            archive_active(target + 1, first_stack.clone()),
            expected_args.clone(),
        );
        let mut branch_state = start;
        let mut branch_steps = None;
        for steps in 0..=1200 {
            if branch_state == expected_branch {
                branch_steps = Some(steps);
                break;
            }
            if steps < 1200 {
                branch_state = lo_step(&branch_state)
                    .expect("mixed counter remains reducible during zero branch");
            }
        }
        let branch_steps = branch_steps
            .unwrap_or_else(|| panic!("mixed zero branch not found m={m} target={target}"));
        zero_reentries += 1;

        let frame = archive_frame(target + 1);
        let mut levels = vec![m + 2];
        let mut previous_args = expected_args;
        let mut growth_state = expected_branch.clone();
        let mut round_steps = Vec::new();
        for round in 1..=6 {
            let payload = archive_tower_stack(&levels, frame.clone());
            let next_payload = app(tower(target + 2), payload.clone());
            let stack_history = archive_tower_stack_history(&levels, &frame, &next_payload);
            let generated = app(app(tower(target), payload), next_payload.clone());
            let mut next_args = stack_history;
            next_args.push(generated);
            next_args.extend(previous_args.clone());
            let mut next_levels = vec![target + 2];
            next_levels.extend(levels);
            let expected_growth = apply(
                archive_active(
                    target + 1,
                    archive_tower_stack(&next_levels, frame.clone()),
                ),
                next_args.clone(),
            );
            let mut candidate = growth_state.clone();
            let mut steps_to_growth = None;
            for steps in 0..=512 {
                if candidate == expected_growth {
                    steps_to_growth = Some(steps);
                    break;
                }
                if steps < 512 {
                    candidate = lo_step(&candidate)
                        .expect("mixed stack state remains reducible");
                }
            }
            let steps_to_growth = steps_to_growth.unwrap_or_else(|| {
                panic!("mixed stack growth round {round} not found m={m} target={target}")
            });
            round_steps.push(steps_to_growth);
            let stack_payload = archive_tower_stack(&next_levels, frame.clone());
            assert_ne!(spine_arguments(&stack_payload).len(), 4);
            for count in 0..=5 {
                let counter_payload = archive_payload(count, target + 1, frame.clone());
                assert_ne!(
                    spine_arguments(&stack_payload).len(),
                    spine_arguments(&counter_payload).len(),
                    "stack/counter arity collision m={m} target={target} round={round}"
                );
            }
            growth_state = expected_growth;
            previous_args = next_args;
            levels = next_levels;
        }
        stack_growths += round_steps.len();
        println!(
            "archive_mixed_control	outer_level={m}	target={target}	count_start=1	zero_branch_steps={branch_steps}	stack_growth_rounds={}	stack_growth_steps={round_steps:?}	suffix_markers=2	branch_leaves={}	final_leaves={}",
            round_steps.len(),
            leaves(&expected_branch),
            leaves(&growth_state),
        );
    }
    println!(
        "archive_mixed_control_summary	positive_decrement_cases={positive_decrements}	zero_reentries={zero_reentries}	stack_growths={stack_growths}"
    );
}

fn has_active_prefix_with_marker(term: &Expr, active_core: &Expr, marker: &Expr) -> bool {
    let term_args = spine_arguments(term);
    let core_args = spine_arguments(active_core);
    term_args.len() > core_args.len()
        && term_args[..core_args.len()] == core_args[..]
        && term_args.last() == Some(&marker)
}

fn archive_conditional_update_probe() {
    let next = 2;
    let continuation = archive_frame(next);
    let suffix = [Expr::Var(71), Expr::Var(72)];

    let positive_step = app(Expr::S, continuation.clone());
    let positive_seed = app(tower(2), positive_step.clone());
    let positive_payload = app(
        app(tower(0), positive_step.clone()),
        positive_seed.clone(),
    );
    let positive_recursive = app(positive_seed, positive_payload.clone());
    let positive_expected = apply(
        archive_active(next, positive_payload.clone()),
        [positive_recursive.clone(), suffix[0].clone(), suffix[1].clone()],
    );
    let positive_actual = reduce_exactly(
        apply(archive_invoke(1, continuation.clone()), suffix.clone()),
        5,
    );
    assert_eq!(positive_actual, positive_expected);
    let positive_next_seed = app(tower(3), positive_payload.clone());
    let positive_next_record = app(
        app(tower(1), positive_payload.clone()),
        positive_next_seed.clone(),
    );
    let positive_followup = app(
        app(positive_payload.clone(), positive_next_seed),
        positive_next_record,
    );
    assert_eq!(
        reduce_exactly(positive_actual.clone(), 2),
        apply(
            positive_followup,
            [positive_recursive.clone(), suffix[0].clone(), suffix[1].clone()],
        ),
        "positive callback feeds the common active iterator"
    );

    let zero_step = app(Expr::S, continuation.clone());
    let zero_seed = app(tower(1), zero_step.clone());
    let zero_tail = apply(
        zero_step.clone(),
        [app(b(), zero_step.clone()), zero_seed.clone()],
    );
    let zero_payload = app(app(tower(0), zero_step.clone()), zero_tail.clone());
    let zero_recursive = app(zero_tail.clone(), zero_payload.clone());
    let zero_copied_tail = apply(zero_step, [zero_seed, zero_tail]);
    let zero_expected = apply(
        archive_active(next, zero_payload.clone()),
        [
            zero_recursive.clone(),
            zero_copied_tail.clone(),
            suffix[0].clone(),
            suffix[1].clone(),
        ],
    );
    let zero_actual = reduce_exactly(
        apply(archive_invoke(0, continuation.clone()), suffix.clone()),
        10,
    );
    assert_eq!(zero_actual, zero_expected);
    let zero_next_seed = app(tower(3), zero_payload.clone());
    let zero_next_record = app(
        app(tower(1), zero_payload.clone()),
        zero_next_seed.clone(),
    );
    let zero_followup = app(
        app(zero_payload.clone(), zero_next_seed),
        zero_next_record,
    );
    assert_eq!(
        reduce_exactly(zero_actual.clone(), 2),
        apply(
            zero_followup,
            [
                zero_recursive.clone(),
                zero_copied_tail.clone(),
                suffix[0].clone(),
                suffix[1].clone(),
            ],
        ),
        "zero callback feeds the common active iterator"
    );
    assert_ne!(zero_actual, positive_actual);
    for marker in [71, 72] {
        assert_eq!(occurrences(&zero_actual, marker), 1);
        assert_eq!(occurrences(&positive_actual, marker), 1);
    }

    let positive_seed = app(tower(3), app(Expr::S, continuation.clone()));
    let mut positive_tower_seeds = vec![positive_seed.clone()];
    for _ in 0..5 {
        let next_seed = app(tower(3), positive_tower_seeds.last().unwrap().clone());
        positive_tower_seeds.push(next_seed);
    }
    let positive_reset_seed = |seed: Expr| {
        app(
            app(positive_step.clone(), app(b(), positive_step.clone())),
            seed,
        )
    };
    let positive_one = archive_payload(1, next, positive_seed.clone());
    let positive_call_callback = app(positive_seed.clone(), positive_one);
    let positive_zero = archive_payload(0, next, positive_seed.clone());
    let positive_outer_seed = app(tower(next + 1), positive_zero.clone());
    let positive_outer_predecessor = app(
        app(tower(next - 1), positive_zero.clone()),
        positive_outer_seed.clone(),
    );
    let positive_step = app(Expr::S, continuation.clone());
    let positive_tail = app(
        app(positive_step.clone(), app(b(), positive_step.clone())),
        positive_seed.clone(),
    );
    let positive_handoff_call = app(
        app(positive_seed.clone(), positive_tail.clone()),
        app(app(positive_step.clone(), positive_seed.clone()), positive_tail.clone()),
    );
    let mut positive_handoff_history = vec![positive_outer_seed, positive_outer_predecessor];
    positive_handoff_history.extend(archive_positive_payload_history(
        next - 1,
        0,
        &app(tower(3), app(Expr::S, continuation.clone())),
    ));
    positive_handoff_history.extend([
        positive_call_callback,
        suffix[0].clone(),
        suffix[1].clone(),
    ]);
    let positive_handoff_expected = apply(positive_handoff_call, positive_handoff_history);
    let mut positive_handoff_actual = apply(
        archive_invoke(2, continuation.clone()),
        suffix.clone(),
    );
    let mut positive_handoff_steps = 0;
    while positive_handoff_actual != positive_handoff_expected && positive_handoff_steps < 128 {
        positive_handoff_actual = lo_step(&positive_handoff_actual)
            .expect("positive branch remains reducible before the seed handoff");
        positive_handoff_steps += 1;
    }
    assert_eq!(positive_handoff_actual, positive_handoff_expected);

    let zero_step = app(Expr::S, continuation.clone());
    let zero_seed = apply(
        zero_step.clone(),
        [app(b(), zero_step.clone()), app(tower(1), zero_step.clone())],
    );
    let zero_seed_callback = app(zero_seed.clone(), zero_payload.clone());
    let zero_seed_copy = app(
        app(zero_step.clone(), app(tower(1), zero_step.clone())),
        zero_seed.clone(),
    );
    let zero_handoff_tail = app(
        app(zero_step.clone(), app(b(), zero_step.clone())),
        zero_seed.clone(),
    );
    let zero_handoff_call = app(
        app(zero_seed.clone(), zero_handoff_tail.clone()),
        app(app(zero_step.clone(), zero_seed.clone()), zero_handoff_tail.clone()),
    );
    let zero_outer_seed = app(tower(next + 1), zero_payload.clone());
    let zero_outer_predecessor = app(
        app(tower(next - 1), zero_payload.clone()),
        zero_outer_seed.clone(),
    );
    let zero_handoff_expected = apply(
        zero_handoff_call,
        [
            zero_outer_seed.clone(),
            zero_outer_predecessor.clone(),
            zero_seed_callback.clone(),
            zero_seed_copy.clone(),
            suffix[0].clone(),
            suffix[1].clone(),
        ],
    );
    let mut zero_handoff_actual =
        apply(archive_invoke(0, continuation.clone()), suffix.clone());
    let mut zero_handoff_steps = 0;
    while zero_handoff_actual != zero_handoff_expected && zero_handoff_steps < 128 {
        zero_handoff_actual = lo_step(&zero_handoff_actual)
            .expect("zero branch remains reducible before the seed handoff");
        zero_handoff_steps += 1;
    }
    assert_eq!(zero_handoff_actual, zero_handoff_expected);
    let zero_orbit_step = app(Expr::S, continuation.clone());
    let zero_base = app(tower(1), zero_orbit_step.clone());
    let zero_a0 = app(tower(3), zero_base.clone());
    let zero_norm_predecessor = archive_payload(0, 2, zero_a0.clone());
    let zero_norm_outer = app(app(tower(1), zero_base.clone()), zero_a0.clone());
    let zero_norm_base_callback = app(app(b(), zero_orbit_step.clone()), zero_base.clone());
    let zero_norm_tail = app(
        app(zero_orbit_step.clone(), app(b(), zero_orbit_step.clone())),
        zero_seed.clone(),
    );
    let zero_norm_pending = app(
        app(zero_orbit_step.clone(), zero_seed.clone()),
        zero_norm_tail.clone(),
    );
    let zero_norm_expected = apply(
        archive_active(2, zero_norm_predecessor),
        [
            app(zero_a0.clone(), archive_payload(0, 2, zero_a0.clone())),
            zero_norm_outer,
            zero_norm_base_callback,
            zero_norm_tail,
            zero_norm_pending,
            zero_outer_seed.clone(),
            zero_outer_predecessor.clone(),
            zero_seed_callback.clone(),
            zero_seed_copy.clone(),
            suffix[0].clone(),
            suffix[1].clone(),
        ],
    );
    let zero_norm_actual = reduce_exactly(zero_handoff_actual.clone(), 8);
    let actual_args = spine_arguments(&zero_norm_actual);
    assert_eq!(
        zero_norm_actual,
        zero_norm_expected,
        "the zero seed-call residual normalizes to the first count-zero orbit state in eight contractions"
    );
    println!("archive_zero_seed_orbit_normalization\tsteps=8\targuments={}", actual_args.len());
    for counter in 0..=3 {
        let frame = archive_frame(2);
        let base = app(tower(counter + 1), app(Expr::S, frame));
        let seed = app(tower(3), base);
        let next_seed = app(tower(3), seed.clone());
        let mut state = apply(
            archive_active(2, archive_payload(counter, 2, seed)),
            suffix.clone(),
        );
        let cycle_steps = 12 * counter + 30;
        for _ in 0..cycle_steps {
            state = lo_step(&state).expect("indexed counter/stack cycle remains reducible");
        }
        let (index, payload) = archive_active_prefix(&state, 8)
            .expect("counter/stack cycle ends at an active archive state");
        assert_eq!(index, 2);
        assert_eq!(payload, archive_payload(counter, 2, next_seed));
        for marker in [71, 72] {
            assert_eq!(occurrences(&state, marker), 1);
        }
        println!("archive_restored_counter_stack_increment\tcounter={counter}\tsteps={cycle_steps}\tmarkers=2");
    }
    for counter in 0..=3 {
        for reset_level in 0..=3 {
            let frame = archive_frame(2);
            let base = app(tower(reset_level + 1), app(Expr::S, frame));
            let seed = app(tower(3), base);
            let next_seed = app(tower(3), seed.clone());
            let mut state = apply(
                archive_active(2, archive_payload(counter, 2, seed)),
                suffix.clone(),
            );
            let steps = 6 * counter + 6 * reset_level + 30;
            for _ in 0..steps {
                state = lo_step(&state).expect("counter reset cycle remains reducible");
            }
            let (index, payload) = archive_active_prefix(&state, 8)
                .expect("counter reset cycle ends at an active archive state");
            assert_eq!(index, 2);
            assert_eq!(payload, archive_payload(reset_level, 2, next_seed));
            for marker in [71, 72] {
                assert_eq!(occurrences(&state, marker), 1);
            }
            println!("archive_counter_set_to_archived_level\tinput={counter}\treset={reset_level}\tsteps={steps}\tmarkers=2");
        }
    }
    for (counter, reset_level, rounds) in [(0, 3, 2), (2, 0, 1), (3, 2, 3)] {
        let frame = archive_frame(2);
        let base = app(tower(reset_level + 1), app(Expr::S, frame));
        let seed = archive_tower_stack(&[3], base.clone());
        let expected_seed = archive_tower_stack(&vec![3; rounds + 2], base);
        let mut state = apply(
            archive_active(2, archive_payload(counter, 2, seed)),
            suffix.clone(),
        );
        let reset_steps = 6 * counter + 6 * reset_level + 30;
        let orbit_steps = 2 * rounds * rounds + (12 * reset_level + 32) * rounds;
        let total_steps = reset_steps + orbit_steps;
        for _ in 0..total_steps {
            state = lo_step(&state).expect("reset then stack orbit remains reducible");
        }
        let (index, payload) = archive_active_prefix(&state, 8)
            .expect("reset then orbit ends at an active archive state");
        assert_eq!(index, 2);
        assert_eq!(payload, archive_payload(reset_level, 2, expected_seed));
        for marker in [71, 72] {
            assert_eq!(occurrences(&state, marker), 1);
        }
        println!("archive_counter_reset_then_stack_orbit\tinput={counter}\treset={reset_level}\trounds={rounds}\tsteps={total_steps}\tmarkers=2");
    }
    let mut zero_a_seeds = vec![app(
        tower(3),
        zero_base.clone(),
    )];
    for _ in 0..12 {
        let next_seed = app(tower(3), zero_a_seeds.last().unwrap().clone());
        zero_a_seeds.push(next_seed);
    }
    let zero_b_seed = |seed: Expr| {
        app(
            app(zero_orbit_step.clone(), app(b(), zero_orbit_step.clone())),
            seed,
        )
    };
    for (name, mut state) in [
        ("positive", positive_handoff_actual.clone()),
        ("zero", zero_handoff_actual.clone()),
    ] {
        let mut active_prefixes = Vec::new();
        let mut zero_readbacks = Vec::new();
        let mut scanned = 0usize;
        let scan_limit = if name == "zero" { 600 } else { 300 };
        for step in 0..=scan_limit {
            if name == "positive" && matches!(step, 68 | 77 | 81 | 85) {
                let phase_a = positive_tower_seeds[1].clone();
                let phase_b = positive_reset_seed(phase_a.clone());
                let phase_a_next = positive_tower_seeds[2].clone();
                let labels = [
                    ("A0", &phase_a),
                    ("B0", &phase_b),
                    ("A1", &phase_a_next),
                ];
                let active = archive_active_prefix(&state, 8);
                if step == 68 || step == 85 {
                    let (_, payload) = active
                        .as_ref()
                        .expect("the B0-to-A1 endpoints decode as active prefixes");
                    let expected_seed = if step == 68 { &phase_b } else { &phase_a_next };
                    assert_eq!(spine_arguments(payload).get(3), Some(&expected_seed));
                }
                let readback = active.map(|(index, payload)| {
                    let modes = archive_mode_candidates(&payload, 3);
                    let seed = spine_arguments(&payload)
                        .get(3)
                        .map(|seed| pretty_labeled(seed, &labels, 10));
                    (index, modes, seed)
                });
                println!("archive_seed_handoff_B0_to_A1_trace\tstep={step}\treadback={readback:?}");
            }
            if name == "positive" && (75..85).contains(&step) {
                let (_, address) = lo_step_with_address(&state)
                    .expect("B0-to-A1 trace remains reducible before its endpoint");
                let redex_argument_leaves: Vec<_> = spine_arguments(expr_at_address(&state, &address))
                    .iter()
                    .map(|arg| leaves(arg))
                    .collect();
                println!("archive_seed_handoff_B0_to_A1_step\tstep={step}\tredex={address}\tredex_arg_leaves={redex_argument_leaves:?}");
            }
            if name == "positive" && matches!(step, 31 | 37 | 43 | 56 | 77 | 81 | 85) {
                let decoded = archive_active_prefix(&state, 8).map(|(index, payload)| {
                    (index, archive_mode_candidates(&payload, 3), leaves(&payload))
                });
                println!("archive_seed_handoff_window\tstep={step}\tdecoded={decoded:?}");
            }
            if name == "positive" && step == 81 {
                assert!(
                    archive_active_prefix(&state, 8).is_none(),
                    "the guessed repeated-tower state at +81 is not a decoded active prefix"
                );
            }
            if name == "positive" && step == 77 {
                let (index, payload) = archive_active_prefix(&state, 8)
                    .expect("the bounded trace has an active-index-two prefix at +77");
                assert_eq!(index, 2);
                assert!(archive_mode_candidates(&payload, 3).is_empty());
            }
            if let Some((index, payload)) = archive_active_prefix(&state, 8) {
                let candidates = archive_mode_candidates(&payload, 3);
                if name == "zero" && !candidates.is_empty() {
                    let phase = (0..12).find_map(|round| {
                        if step == 8 + 2 * round * round + 28 * round {
                            Some((round, false))
                        } else if step == 21 + 2 * round * round + 30 * round {
                            Some((round, true))
                        } else {
                            None
                        }
                    });
                    if let Some((round, is_b)) = phase {
                        let seed = if is_b {
                            zero_b_seed(zero_a_seeds[round].clone())
                        } else {
                            zero_a_seeds[round].clone()
                        };
                        assert_eq!(index, 2);
                        assert_eq!(spine_arity(&payload), 4);
                        assert_eq!(
                            payload,
                            archive_payload(0, 2, seed),
                            "zero route endpoint has the exact indexed seed at offset {step}"
                        );
                    }
                    let modes = candidates
                        .iter()
                        .map(|candidate| candidate.split(",seed_prefix=").next().unwrap_or(candidate).to_string())
                        .collect::<Vec<_>>();
                    let seed_leaves = candidates
                        .first()
                        .and_then(|candidate| candidate.split("seed_leaves=").nth(1))
                        .and_then(|tail| tail.split(',').next())
                        .and_then(|number| number.parse::<usize>().ok());
                    zero_readbacks.push((step, index, spine_arity(&payload), seed_leaves, modes));
                }
                if name == "positive" {
                    let expected = match step {
                        31 => Some((2, 44)),
                        37 => Some((1, 44)),
                        43 => Some((0, 44)),
                        56 => Some((2, 90)),
                        62 => Some((1, 90)),
                        68 => Some((0, 90)),
                        85 => Some((2, 55)),
                        91 => Some((1, 55)),
                        97 => Some((0, 55)),
                        112 => Some((2, 101)),
                        118 => Some((1, 101)),
                        124 => Some((0, 101)),
                        143 => Some((2, 66)),
                        149 => Some((1, 66)),
                        155 => Some((0, 66)),
                        172 => Some((2, 112)),
                        178 => Some((1, 112)),
                        184 => Some((0, 112)),
                        205 => Some((2, 77)),
                        211 => Some((1, 77)),
                        217 => Some((0, 77)),
                        236 => Some((2, 123)),
                        242 => Some((1, 123)),
                        248 => Some((0, 123)),
                        271 => Some((2, 88)),
                        277 => Some((1, 88)),
                        283 => Some((0, 88)),
                        _ => None,
                    };
                    if let Some((count, seed_leaves)) = expected {
                        assert_eq!(index, 2, "active index at +{step}");
                        let prefix = format!(
                            "archive_payload_shape(count={count},frame=2,seed_leaves={seed_leaves},"
                        );
                        assert!(
                            candidates.iter().any(|candidate| candidate.starts_with(&prefix)),
                            "positive payload mode at +{step} did not decode as {prefix}: {candidates:?}"
                        );
                    }
                }
                if name == "positive" && step >= 85 {
                    let first_reset_seed = app(tower(3), positive_seed.clone());
                    let tail_reset_seed = positive_reset_seed(first_reset_seed.clone());
                    let second_tower_seed = positive_tower_seeds[2].clone();
                    let second_reset_seed = positive_reset_seed(second_tower_seed.clone());
                    let third_tower_seed = positive_tower_seeds[3].clone();
                    let third_reset_seed = positive_reset_seed(third_tower_seed.clone());
                    let fourth_tower_seed = positive_tower_seeds[4].clone();
                    let fourth_reset_seed = positive_reset_seed(fourth_tower_seed.clone());
                    let labels = [
                        ("base", &positive_seed),
                        ("first_reset", &first_reset_seed),
                        ("tail_reset", &tail_reset_seed),
                        ("second_tower", &second_tower_seed),
                        ("second_reset", &second_reset_seed),
                        ("third_tower", &third_tower_seed),
                        ("third_reset", &third_reset_seed),
                        ("fourth_tower", &fourth_tower_seed),
                        ("fourth_reset", &fourth_reset_seed),
                    ];
                    let seed_view = spine_arguments(&payload).get(3)
                        .map(|seed| pretty_labeled(seed, &labels, 12));
                    let candidate_modes: Vec<_> = candidates.iter()
                        .map(|candidate| candidate.split(",seed_prefix=").next().unwrap_or(candidate))
                        .collect();
                    println!("archive_seed_handoff_late_prefix\tstep={step}\tindex={index}\tpayload_leaves={}\tpayload_arity={}\tmodes={candidate_modes:?}\tseed={seed_view:?}", leaves(&payload), spine_arity(&payload));
                }
                if matches!((name, step), ("positive", 56 | 85) | ("zero", 2 | 8)) {
                    let seed_readback = spine_arguments(&payload).get(3).map(|seed| {
                        let (step_term, selected_seed, handoff_tail) = if name == "positive" {
                            (
                                &positive_step,
                                &positive_seed,
                                &positive_tail,
                            )
                        } else {
                            (
                                &zero_step,
                                &zero_seed,
                                &zero_handoff_tail,
                            )
                        };
                        let labels = [
                            ("continuation", &continuation),
                            ("step", step_term),
                            ("selected_seed", selected_seed),
                            ("handoff_tail", handoff_tail),
                        ];
                        format!("{seed:?}; labeled={}", pretty_labeled(seed, &labels, 80))
                    });
                    println!(
                        "archive_seed_handoff_target_ast\tbranch={name}\tstep={step}\tpayload_arity={}\tseed_readback={seed_readback:?}",
                        spine_arity(&payload)
                    );
                }
                if name == "positive" {
                    let expected = match step {
                        4 => Some((2, 79)),
                        10 => Some((1, 79)),
                        16 => Some((0, 79)),
                        31 => Some((2, 44)),
                        37 => Some((1, 44)),
                        43 => Some((0, 44)),
                        56 => Some((2, 90)),
                        85 => Some((2, 55)),
                        91 => Some((1, 55)),
                        97 => Some((0, 55)),
                        112 => Some((2, 101)),
                        143 => Some((2, 66)),
                        172 => Some((2, 112)),
                        205 => Some((2, 77)),
                        236 => Some((2, 123)),
                        271 => Some((2, 88)),
                        _ => None,
                    };
                    if let Some((count, seed_leaves)) = expected {
                        let prefix = format!(
                            "archive_payload_shape(count={count},frame=2,seed_leaves={seed_leaves},"
                        );
                        assert!(
                            candidates.iter().any(|candidate| candidate.starts_with(&prefix)),
                            "positive active prefix at +{step} did not decode as {prefix}: {candidates:?}"
                        );
                    }
                    let expected_seed = match step {
                        31 | 37 | 43 => Some(positive_tower_seeds[1].clone()),
                        56 => Some(positive_reset_seed(positive_tower_seeds[1].clone())),
                        85 | 91 | 97 => Some(positive_tower_seeds[2].clone()),
                        112 => Some(positive_reset_seed(positive_tower_seeds[2].clone())),
                        143 => Some(positive_tower_seeds[3].clone()),
                        172 => Some(positive_reset_seed(positive_tower_seeds[3].clone())),
                        205 => Some(positive_tower_seeds[4].clone()),
                        236 => Some(positive_reset_seed(positive_tower_seeds[4].clone())),
                        271 => Some(positive_tower_seeds[5].clone()),
                        _ => None,
                    };
                    if let Some(expected_seed) = expected_seed {
                        assert_eq!(
                            spine_arguments(&payload).get(3),
                            Some(&&expected_seed),
                            "positive seed recurrence at +{step}"
                        );
                    }
                } else if name == "zero" {
                    let expected_seed = match step {
                        8 => Some(40),
                        21 => Some(86),
                        38 => Some(51),
                        53 => Some(97),
                        _ => None,
                    };
                    if let Some(seed_leaves) = expected_seed {
                        let prefix = format!(
                            "archive_payload_shape(count=0,frame=2,seed_leaves={seed_leaves},"
                        );
                        assert!(
                            candidates.iter().any(|candidate| candidate.starts_with(&prefix)),
                            "zero active prefix at +{step} did not decode as {prefix}: {candidates:?}"
                        );
                    }
                    if matches!(step, 2 | 30 | 62) {
                        assert_eq!(spine_arity(&payload), 3, "zero arity-three prefix +{step}");
                    }
                }
                if active_prefixes.len() < 8 {
                    active_prefixes.push((
                        step,
                        index,
                        leaves(&payload),
                        spine_arity(&payload),
                        spine_arity(&state).saturating_sub(4),
                        pretty_shape(&shape_of(&payload), 8),
                        candidates,
                    ));
                }
            }
            scanned = step;
            if leaves(&state) > 250_000 || step == scan_limit {
                break;
            }
            let Some(next) = lo_step(&state) else {
                break;
            };
            state = next;
        }
        assert_eq!(occurrences(&state, 71), 1, "{name} marker 71");
        assert_eq!(occurrences(&state, 72), 1, "{name} marker 72");
        println!(
            "archive_seed_handoff_followup\tbranch={name}\tactive_prefixes=(steps,index,payload_leaves,payload_arity,trailing_args,payload_shape,known_mode_matches)={active_prefixes:?}\tsteps_scanned={scanned}\tendpoint_leaves={}",
            leaves(&state)
        );
        if name == "zero" {
            println!("archive_zero_branch_counter_candidates\t{zero_readbacks:?}");
        }
    }
    println!(
        "archive_conditional_update\tpositive_steps=5\tzero_steps=10\tcommon_followup_steps=2\tpositive_seed_handoff_steps={positive_handoff_steps}\tzero_seed_handoff_steps={zero_handoff_steps}\tpositive_suffix=2\tzero_suffix=2\tpositive_retained=1\tzero_retained=2\tcommon_continuation=frame2"
    );
}

fn archive_zero_stack_sentinel_probe() {
    let marker = Expr::Var(96);
    let levels_cases = [vec![0], vec![1, 0], vec![0, 1], vec![2, 0], vec![0, 2]];
    let mut payload_hits = 0usize;
    let mut completed = 0usize;
    for active_index in 1..=3 {
        for levels in &levels_cases {
            let frame = archive_frame(active_index);
            let start = apply(
                archive_active(active_index, archive_tower_stack(levels, frame)),
                [marker.clone()],
            );
            let mut state = start.clone();
            let mut hit = None;
            let mut scanned = 0usize;
            for step in 0..=2048 {
                if spine_arguments(&state).last().copied() == Some(&marker) {
                    'candidates: for count in 0..=3 {
                        for frame_level in 0..=3 {
                            for seed_level in 0..=3 {
                                for counter_index in 1..=4 {
                                    let candidate = archive_active(
                                        counter_index,
                                        archive_payload(
                                            count,
                                            frame_level,
                                            archive_frame(seed_level),
                                        ),
                                    );
                                    if has_active_prefix_with_marker(&state, &candidate, &marker) {
                                        hit = Some((
                                            step,
                                            counter_index,
                                            count,
                                            frame_level,
                                            seed_level,
                                        ));
                                        break 'candidates;
                                    }
                                }
                            }
                        }
                    }
                }
                if hit.is_some() || step == 2048 {
                    break;
                }
                state = match lo_step(&state) {
                    Some(next) => next,
                    None => break,
                };
                scanned += 1;
                assert!(leaves(&state) < 500_000, "sentinel leaf guard");
                assert_eq!(
                    spine_arguments(&state).last().copied(),
                    Some(&marker),
                    "sentinel lost suffix"
                );
            }
            if let Some((step, counter_index, count, frame_level, seed_level)) = hit {
                payload_hits += 1;
                println!(
                    "archive_zero_stack_sentinel_hit\tactive_index={active_index}\tlevels={levels:?}\tstep={step}\tcounter_index={counter_index}\tcounter={count}\tframe_level={frame_level}\tseed_level={seed_level}"
                );
            } else {
                let normal_form = lo_step(&state).is_none();
                completed += 1;
                println!(
                    "archive_zero_stack_sentinel_no_hit\tactive_index={active_index}\tlevels={levels:?}\tsteps_scanned={scanned}\tnormal_form={normal_form}\tleaves={}\tsuffix_marker=retained\tno_payload_counter_match=true",
                    leaves(&state),
                );
            }
        }
    }
    println!(
        "archive_zero_stack_sentinel_summary\ttraces={completed}\tpayload_counter_hits={payload_hits}\tscan_cap=2048\tlevels_cases={}",
        levels_cases.len(),
    );
}

fn archive_zero_counter_reset_probe() {
    let frame = archive_frame(0);
    let marker = Expr::Var(95);
    let current_payload = archive_payload(1, 0, frame.clone());
    let zero_payload = archive_payload(0, 0, frame.clone());
    let outer_seed = app(tower(1), current_payload.clone());
    let tail = apply(
        current_payload.clone(),
        [app(b(), current_payload.clone()), outer_seed.clone()],
    );
    let outer_predecessor = apply(tower(0), [current_payload.clone(), tail.clone()]);
    let selected = apply(current_payload.clone(), [outer_seed, tail.clone()]);
    let mut decrement_history = vec![
        app(frame.clone(), zero_payload.clone()),
        tail,
        outer_predecessor,
        selected,
    ];
    decrement_history.push(marker.clone());
    let start = apply(
        archive_active(0, current_payload),
        [marker.clone()],
    );
    let expected_zero = apply(archive_active(0, zero_payload), decrement_history);
    let mut state = reduce_exactly(start, 11);
    assert_eq!(state, expected_zero, "zero-index counter decrement endpoint");

    let mut first_archive_frame = None;
    let mut first_bpower = None;
    let mut first_payload_counter = None;
    let mut checked_steps = 0usize;
    let mut stopped_by_leaf_cap = false;
    for offset in 1..=500 {
        let (next, address) = lo_step_with_address(&state)
            .expect("zero-index counter tail remains reducible");
        if offset <= 22 {
            println!("archive_zero_counter_redex\toffset={offset}\taddress={address}");
        }
        state = next;
        checked_steps = offset;
        if has_active_prefix_with_marker(&state, &archive_active(0, frame.clone()), &marker) {
            first_archive_frame = Some(offset);
        }
        if (7..=22).contains(&offset) {
            let labels = [
                ("frame0", &frame),
                ("zero_payload", &expected_zero),
                ("marker", &marker),
            ];
            let args = spine_arguments(&state);
            let mut head = &state;
            while let Expr::App(left, _) = head {
                head = left;
            }
            let root_head = pretty_labeled(head, &labels, 9);
            if offset == 7 {
                println!(
                    "archive_zero_counter_root_redex_at7={}",
                    root_contract(&state).is_some()
                );
            }
            if offset == 20 {
                let relay_value = app(b(), app(Expr::S, frame.clone()));
                assert_eq!(head, &Expr::S, "frame relay root head");
                assert!(args.len() >= 3, "frame relay source has three arguments");
                assert_eq!(args[0], &frame, "frame relay first argument");
                assert_eq!(args[1], &relay_value, "frame relay value argument");
                assert_eq!(args[2], &frame, "frame relay duplicated frame argument");
                println!("archive_zero_counter_frame_relay_source=true");
            }
            println!(
                "archive_zero_counter_checkpoint	step={offset}	spine_arity={}	first_args={:?}",
                args.len(),
                args.iter()
                    .take(3)
                    .map(|arg| pretty_labeled(arg, &labels, 9))
                    .collect::<Vec<_>>(),
            );
            println!("archive_zero_counter_root_head\tstep={offset}\t{root_head}");
        }
        for depth in 1..=12 {
            let candidate = archive_active(0, b_iter(depth, frame.clone()));
            if has_active_prefix_with_marker(&state, &candidate, &marker) {
                first_bpower = Some((offset, depth));
                break;
            }
        }
        for count in 1..=12 {
            let candidate = archive_active(0, archive_payload(count, 0, frame.clone()));
            if has_active_prefix_with_marker(&state, &candidate, &marker) {
                first_payload_counter = Some((offset, count));
                break;
            }
        }
        if first_bpower.is_some() || first_payload_counter.is_some() {
            break;
        }
        let size = leaves(&state);
        if size > 250_000 {
            stopped_by_leaf_cap = true;
            break;
        }
    }
    println!(
        "archive_zero_counter_reset	decrement_lo_steps=11	search_steps={checked_steps}	first_archive_frame={first_archive_frame:?}	first_bpower={first_bpower:?}	first_payload_counter={first_payload_counter:?}	leaf_cap=250000	stopped_by_leaf_cap={stopped_by_leaf_cap}	final_leaves={}	marker_occurrences={}",
        leaves(&state),
        occurrences(&state, 95),
    );
}

/// Parse the exact B06 spine frame `S S payload continuation argument ...`.
/// The residual spine is returned verbatim as passive history.
fn decode_b06_call_input(term: &Expr) -> Option<(Expr, Expr, Expr, Vec<Expr>)> {
    let mut head = term;
    while let Expr::App(left, _) = head {
        head = left;
    }
    let arguments = spine_arguments(term);
    if *head != Expr::S || arguments.len() < 4 || *arguments[0] != Expr::S {
        return None;
    }
    Some((
        arguments[1].clone(),
        arguments[2].clone(),
        arguments[3].clone(),
        arguments[4..]
            .iter()
            .map(|argument| (*argument).clone())
            .collect(),
    ))
}

/// Widened experimental grammar: accept any first spine argument as a tag
/// and read the next three fields. This remains a candidate parser until its
/// transition invariants are proved.
fn decode_b06_call_input_any_tag(
    term: &Expr,
) -> Option<(Expr, Expr, Expr, Vec<Expr>)> {
    let mut head = term;
    while let Expr::App(left, _) = head {
        head = left;
    }
    let arguments = spine_arguments(term);
    if *head != Expr::S || arguments.len() < 4 {
        return None;
    }
    Some((
        arguments[1].clone(),
        arguments[2].clone(),
        arguments[3].clone(),
        arguments[4..]
            .iter()
            .map(|argument| (*argument).clone())
            .collect(),
    ))
}

fn b06_step234_frame(depth: usize, history: &[Expr]) -> Expr {
    let q = app(b(), app(b(), Expr::S));
    let seed = app(app(b(), tower(0)), q.clone());
    let cell = app(Expr::S, app(b(), q.clone()));
    let inner = (0..depth + 3).fold(seed, |term, _| app(cell.clone(), term));
    let mut args = vec![Expr::S, Expr::S, app(b(), q), inner];
    args.extend_from_slice(history);
    apply(Expr::S, args)
}

/// Bounded concrete replay of the Lean-proved depth-raising frame macro.
fn b06_step234_depth_raise_trace(iterations: usize) {
    let mut depth = 0usize;
    let history = Vec::new();
    let mut term = b06_step234_frame(depth, &history);
    for pass in 0..iterations {
        let expected_steps = 12 * depth + 94;
        for _ in 0..expected_steps {
            term = lo_step(&term).expect("depth-raising macro remains reducible");
            assert!(leaves(&term) <= 500_000, "trace exceeded leaf guard");
        }
        depth += 2;
        let (payload, continuation, argument, next_history) =
            decode_b06_call_input_any_tag(&term).expect("returned frame decodes");
        let q = app(b(), app(b(), Expr::S));
        assert_eq!(payload, Expr::S);
        assert_eq!(continuation, app(b(), q.clone()));
        assert_eq!(argument, b06_cell_nest(depth + 3, &q));
        assert_eq!(term, b06_step234_frame(depth, &next_history));
        let completed_passes = pass + 1;
        assert_eq!(
            next_history.len(),
            6 * completed_passes * completed_passes + 35 * completed_passes,
            "history growth disagrees with the Lean recurrence",
        );
        println!(
            "b06_step234_depth_raise\tpass={}\tdepth={}\tsteps={}\thistory_len={}\tleaves={}",
            pass + 1,
            depth,
            expected_steps,
            next_history.len(),
            leaves(&term),
        );
    }
}

fn b06_cell_nest(depth: usize, q: &Expr) -> Expr {
    let seed = app(app(b(), tower(0)), q.clone());
    let cell = app(Expr::S, app(b(), q.clone()));
    (0..depth).fold(seed, |term, _| app(cell.clone(), term))
}

/// Follow strict-parser B-call macros and then widened two-step LO windows,
/// reporting where each grammar stops recognizing a term. This is bounded
/// empirical evidence; Lean states only the quantified macro lemmas.
fn archive_wrapped_payload_reentry_probe() {
    let reentry_through_fifth_only = std::env::args().any(|arg| {
        arg == "--b06-reentry-through-fifth-only" || arg == "--b06-fourth-reentry-only"
    });
    let trace_step210_successor = std::env::args()
        .any(|arg| arg == "--b06-step210-successor-trace");
    let trace_step364_tail = std::env::args()
        .any(|arg| arg == "--b06-step364-tail-window");
    let trace_tag_shapes = std::env::args().any(|arg| arg == "--archive-wrapped-payload-tag-shape-only");
    for (label, x) in [("S", Expr::S), ("B", b()), ("T0", tower(0))] {
        let payload = app(b(), x.clone());
        let q = app(b(), payload.clone());
        let seed = app(tower(1), q.clone());
        let tail = apply(q.clone(), [app(b(), q.clone()), seed.clone()]);
        let middle = app(app(tower(0), q.clone()), tail.clone());
        let copied_middle = app(app(payload.clone(), tail.clone()), middle.clone());
        let event = app(app(q.clone(), seed.clone()), tail);
        let payload_call = apply(payload.clone(), [app(b(), q.clone()), seed.clone()]);
        let payload_arg = app(app(tower(0), q.clone()), payload_call.clone());
        let right_call = app(app(q.clone(), seed.clone()), payload_call.clone());
        let marker = Expr::Var(77);
        let initial_history = vec![right_call, middle, copied_middle, event, marker];
        let initial = apply(
            q.clone(),
            std::iter::once(payload_call.clone())
                .chain(std::iter::once(payload_arg.clone()))
                .chain(initial_history.clone()),
        );

        let computed_one = apply(payload.clone(), [payload_call.clone(), payload_arg.clone()]);
        let history_one = std::iter::once(payload_arg.clone())
            .chain(std::iter::once(computed_one))
            .chain(initial_history.clone())
            .collect::<Vec<_>>();
        let second_arg = apply(x.clone(), [app(b(), q.clone()), seed.clone()]);
        let state_one = apply(
            b(),
            [x.clone(), app(b(), q.clone()), seed.clone()]
                .into_iter()
                .chain(history_one.clone()),
        );
        let state_two = apply(
            b(),
            [q.clone(), seed.clone(), second_arg.clone()]
                .into_iter()
                .chain(history_one.clone()),
        );
        let computed_two = apply(q.clone(), [seed.clone(), second_arg.clone()]);
        let fourth_arg = app(app(tower(0), q.clone()), second_arg.clone());
        let state_three = apply(
            b(),
            [tower(0), q.clone(), second_arg.clone()]
                .into_iter()
                .chain(std::iter::once(computed_two.clone()))
                .chain(history_one.clone()),
        );
        let state_four = apply(
            b(),
            [payload.clone(), second_arg.clone(), fourth_arg.clone()]
                .into_iter()
                .chain(std::iter::once(computed_two.clone()))
                .chain(history_one.clone()),
        );
        let computed_four = apply(
            payload.clone(),
            [second_arg.clone(), fourth_arg.clone()],
        );
        let state_five = apply(
            second_arg.clone(),
            [fourth_arg.clone(), computed_four.clone()].into_iter()
                .chain(std::iter::once(computed_two.clone()))
                .chain(history_one.clone()),
        );
        let formal_states = [state_one, state_two, state_three, state_four, state_five.clone()];
        let fifth_head = spine_arguments(&state_five);
        assert!(
            fifth_head.len() >= 4,
            "the widened decoder needs a tag plus three fields for x={label}"
        );
        let mut fifth_spine_head = &state_five;
        while let Expr::App(left, _) = fifth_spine_head {
            fifth_spine_head = left;
        }
        assert_eq!(fifth_spine_head, &Expr::S, "fifth state must be S-headed");
        assert!(
            decode_b06_call_input_any_tag(&state_five).is_some(),
            "the fifth state must pass the widened Rust decoder for x={label}"
        );
        let (fifth_payload, fifth_continuation, fifth_argument, fifth_history) =
            decode_b06_call_input_any_tag(&state_five).unwrap();
        let call_history = std::iter::once(computed_two.clone())
            .chain(history_one.clone())
            .collect::<Vec<_>>();
        match label {
            "S" => assert_eq!(
                (fifth_payload.clone(), fifth_continuation.clone(), fifth_argument.clone(), fifth_history.clone()),
                (seed.clone(), fourth_arg.clone(), computed_four.clone(), call_history.clone()),
                "seed S exact decoder readback must match Lean"
            ),
            "B" => assert_eq!(
                (fifth_payload.clone(), fifth_continuation.clone(), fifth_argument.clone(), fifth_history.clone()),
                (app(b(), q.clone()), seed.clone(), fourth_arg.clone(),
                    std::iter::once(computed_four.clone()).chain(call_history.clone()).collect()),
                "seed B exact decoder readback must match Lean"
            ),
            "T0" => assert_eq!(
                (fifth_payload.clone(), fifth_continuation.clone(), fifth_argument.clone(), fifth_history.clone()),
                (b(), app(b(), q.clone()), seed.clone(),
                    [fourth_arg.clone(), computed_four.clone()].into_iter()
                        .chain(call_history.clone()).collect()),
                "seed T0 exact decoder readback must match Lean"
            ),
            _ => unreachable!(),
        }
        let (decoded_payload, decoded_continuation, decoded_argument, decoded_history) =
            decode_b06_call_input_any_tag(&state_five).unwrap();
        let tag = spine_arguments(&state_five)[0].clone();
        let tag_head = {
            let mut head = &tag;
            while let Expr::App(left, _) = head {
                head = left;
            }
            head.clone()
        };
        assert_eq!(tag_head, Expr::S, "the sixth macro requires an S-headed tag");
        let mut redex_operands = spine_arguments(&tag)
            .into_iter()
            .cloned()
            .collect::<Vec<_>>();
        redex_operands.extend([
            decoded_continuation.clone(),
            app(decoded_payload.clone(), decoded_continuation.clone()),
            decoded_argument.clone(),
        ]);
        assert!(redex_operands.len() >= 3);
        let x_operand = redex_operands[0].clone();
        let y_operand = redex_operands[1].clone();
        let z_operand = redex_operands[2].clone();
        let expected_sixth = apply(
            app(app(x_operand.clone(), z_operand.clone()), app(y_operand.clone(), z_operand)),
            redex_operands.into_iter().skip(3).chain(decoded_history.clone()),
        );
        let first_sixth = lo_step(&state_five).expect("fifth state must take its first LO step");
        let sixth_state = lo_step(&first_sixth).expect("first LO result must take a second step");
        assert_eq!(
            sixth_state, expected_sixth,
            "two-step arbitrary-tag formula must match the sixth state for x={label}"
        );
        let sixth_parse = decode_b06_call_input_any_tag(&sixth_state);
        let sixth_summary = sixth_parse
            .as_ref()
            .map(|(payload, continuation, argument, history)| {
                (
                    leaves(payload),
                    leaves(continuation),
                    leaves(argument),
                    history.len(),
                    history.first().map(|term| leaves(term)),
                )
            });
        let (sixth_payload, sixth_continuation, sixth_argument, sixth_history) =
            sixth_parse.clone().expect("sixth term must pass the widened decoder");
        let sixth_fields_for_seventh = (
            sixth_payload.clone(),
            sixth_continuation.clone(),
            sixth_argument.clone(),
            sixth_history.clone(),
        );
        match label {
            "S" => assert_eq!(
                (sixth_payload, sixth_continuation, sixth_argument, sixth_history),
                (
                    app(q.clone(), fourth_arg.clone()),
                    app(seed.clone(), fourth_arg.clone()),
                    computed_four.clone(),
                    call_history.clone(),
                ),
                "seed S sixth readback must match Lean"
            ),
            "B" => {
                let computed = apply(
                    app(b(), q.clone()),
                    [seed.clone(), fourth_arg.clone()],
                );
                assert_eq!(
                    (sixth_payload, sixth_continuation, sixth_argument, sixth_history),
                    (
                        tower(0),
                        q.clone(),
                        fourth_arg.clone(),
                        [computed, computed_four.clone()]
                            .into_iter()
                            .chain(call_history.clone())
                            .collect(),
                    ),
                    "seed B sixth readback must match Lean"
                );
            }
            "T0" => {
                let z = app(b(), app(b(), q.clone()));
                assert_eq!(
                    (sixth_payload, sixth_continuation, sixth_argument, sixth_history),
                    (
                        app(app(b(), q.clone()), z),
                        seed.clone(),
                        fourth_arg.clone(),
                        std::iter::once(computed_four.clone())
                            .chain(call_history.clone())
                            .collect(),
                    ),
                    "seed T0 sixth readback must match Lean"
                );
            }
            _ => unreachable!(),
        }
        let seventh_mid = lo_step(&sixth_state).expect("sixth state must take its first LO step");
        let seventh_state = lo_step(&seventh_mid).expect("seventh state needs its second LO step");
        let (seventh_payload, seventh_continuation, seventh_argument, seventh_history) =
            decode_b06_call_input_any_tag(&seventh_state)
                .expect("seventh state must pass the widened decoder");
        let seventh_history_len = seventh_history.len();
        let (sixth_payload, sixth_continuation, sixth_argument, sixth_history) =
            sixth_fields_for_seventh;
        match label {
            "S" => assert_eq!(
                (
                    seventh_payload,
                    seventh_continuation,
                    seventh_argument,
                    seventh_history
                ),
                (
                    q.clone(),
                    app(b(), q.clone()),
                    second_arg.clone(),
                    [
                        sixth_continuation.clone(),
                        app(sixth_payload.clone(), sixth_continuation),
                        sixth_argument,
                    ]
                    .into_iter()
                    .chain(sixth_history)
                    .collect(),
                ),
                "seed S seventh readback must match Lean",
            ),
            "B" => assert_eq!(
                (
                    seventh_payload,
                    seventh_continuation,
                    seventh_argument,
                    seventh_history
                ),
                (
                    payload.clone(),
                    sixth_argument.clone(),
                    app(app(tower(0), q.clone()), sixth_argument),
                    sixth_history,
                ),
                "seed B seventh readback must match Lean",
            ),
            "T0" => assert_eq!(
                (
                    seventh_payload,
                    seventh_continuation,
                    seventh_argument,
                    seventh_history
                ),
                (
                    app(app(b(), q.clone()), seed.clone()),
                    app(sixth_payload, seed.clone()),
                    sixth_argument,
                    sixth_history,
                ),
                "seed T0 seventh readback must match Lean",
            ),
            _ => unreachable!(),
        }
        let eighth_mid = lo_step(&seventh_state).expect("seventh state must take its first LO step");
        let eighth_state = lo_step(&eighth_mid).expect("eighth state needs its second LO step");
        let eighth_spine = spine_arguments(&eighth_state);
        let eighth_head = {
            let mut head = &eighth_state;
            while let Expr::App(left, _) = head {
                head = left;
            }
            match head {
                Expr::S => "S",
                Expr::Var(_) => "variable",
                Expr::App(_, _) => unreachable!(),
            }
        };
        let eighth_decoded = decode_b06_call_input_any_tag(&eighth_state);
        let mut s_seed_twenty_two_step = false;
        let mut s_seed_thirty_two_step = false;
        let mut s_seed_forty_six_step = false;
        let mut s_seed_fifty_four_step = false;
        let mut s_seed_fifty_six_step = false;
        let mut s_seed_fifty_eight_step = false;
        let mut s_seed_sixty_step = false;
        let mut s_seed_sixty_two_step = false;
        let mut s_seed_seventy_step = false;
        let mut s_seed_seventy_two_step = false;
        let mut s_seed_seventy_four_step = false;
        let mut s_seed_seventy_six_step = false;
        if label == "S" {
            let (_, _, _, seventh_history) =
                decode_b06_call_input_any_tag(&seventh_state).unwrap();
            assert_eq!(
                eighth_decoded.clone(),
                Some((
                    q.clone(),
                    second_arg.clone(),
                    app(app(q.clone(), app(b(), q.clone())), second_arg.clone()),
                    seventh_history.clone(),
                )),
                "S route eighth readback must match the general Bq recurrence",
            );
            let u = second_arg.clone();
            let v = app(app(q.clone(), app(b(), q.clone())), u.clone());
            let w = app(app(q.clone(), u.clone()), v.clone());
            let mut six_step_state = eighth_state.clone();
            for _ in 0..4 {
                six_step_state = lo_step(&six_step_state).expect("S route six-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&six_step_state),
                Some((
                    app(q.clone(), v.clone()),
                    app(seed.clone(), v.clone()),
                    w.clone(),
                    seventh_history.clone(),
                )),
                "S route six-step endpoint must match the composed Lean recurrence",
            );
            let p = app(app(b(), Expr::S), app(b(), q.clone()));
            let seed_v = app(seed.clone(), v.clone());
            let history8: Vec<Expr> =
                [app(app(q.clone(), v.clone()), seed_v.clone()), w]
                .into_iter()
                .chain(seventh_history.clone())
                .collect();
            let mut eight_step_state = six_step_state;
            for _ in 0..2 {
                eight_step_state =
                    lo_step(&eight_step_state).expect("S route eight-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&eight_step_state),
                Some((
                    p.clone(),
                    u.clone(),
                    seed_v.clone(),
                    history8.clone(),
                )),
                "S route eight-step endpoint must match the indexed-spine Lean recurrence",
            );
            let pu = app(p.clone(), u.clone());
            let qu = app(q.clone(), u.clone());
            let history12: Vec<Expr> = [app(qu, pu.clone()), seed_v]
                .into_iter()
                .chain(history8)
                .collect();
            let mut twelve_step_state = eight_step_state;
            for _ in 0..4 {
                twelve_step_state =
                    lo_step(&twelve_step_state).expect("S route twelve-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&twelve_step_state),
                Some((
                    q.clone(),
                    pu.clone(),
                    app(seed.clone(), pu),
                    history12.clone(),
                )),
                "S route twelve-step endpoint must match the composed Lean recurrence",
            );
            let c = app(p.clone(), u.clone());
            let a = app(seed.clone(), c.clone());
            let history16: Vec<Expr> = [a.clone(), app(app(q.clone(), c), a)]
                .into_iter()
                .chain(history12)
                .collect();
            let arg16 = app(app(Expr::S, app(b(), q.clone())), u.clone());
            let mut sixteen_step_state = twelve_step_state;
            for _ in 0..4 {
                sixteen_step_state =
                    lo_step(&sixteen_step_state).expect("S route sixteen-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&sixteen_step_state),
                Some((q.clone(), u.clone(), arg16.clone(), history16.clone())),
                "S route sixteen-step endpoint must match the composed Lean recurrence",
            );
            let arg22 = app(seed.clone(), arg16.clone());
            let history22: Vec<Expr> = [
                app(app(q.clone(), arg16.clone()), arg22.clone()),
                app(app(q.clone(), u.clone()), arg16.clone()),
            ]
            .into_iter()
            .chain(history16)
            .collect();
            let mut twenty_two_step_state = sixteen_step_state;
            for _ in 0..6 {
                twenty_two_step_state =
                    lo_step(&twenty_two_step_state).expect("S route twenty-two-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&twenty_two_step_state),
                Some((
                    q.clone(),
                    arg22.clone(),
                    app(u.clone(), arg22.clone()),
                    history22.clone(),
                )),
                "S route twenty-two-step endpoint must match the composed Lean recurrence",
            );
            let c24 = arg22.clone();
            let d24 = app(u.clone(), c24.clone());
            let history24: Vec<Expr> = [
                d24.clone(),
                app(app(q.clone(), c24.clone()), d24.clone()),
            ]
            .into_iter()
            .chain(history22)
            .collect();
            let mut twenty_four_step_state = twenty_two_step_state;
            for _ in 0..2 {
                twenty_four_step_state = lo_step(&twenty_four_step_state)
                    .expect("S route twenty-four-step endpoint");
            }
            let a_combinator = app(app(Expr::S, b()), b());
            assert_eq!(
                decode_b06_call_input_any_tag(&twenty_four_step_state),
                Some((a_combinator.clone(), q.clone(), arg16.clone(), history24.clone())),
                "S route twenty-four-step endpoint must expose the A,q spine",
            );
            let f = app(app(a_combinator, q.clone()), arg16.clone());
            let g = app(app(app(b(), Expr::S), arg16.clone()), f.clone());
            let history32: Vec<Expr> = [
                app(u.clone(), f.clone()),
                app(app(q.clone(), f.clone()), app(u.clone(), f.clone())),
                g,
            ]
            .into_iter()
            .chain(history24)
            .collect();
            let mut thirty_two_step_state = twenty_four_step_state;
            for _ in 0..8 {
                thirty_two_step_state = lo_step(&thirty_two_step_state)
                    .expect("S route thirty-two-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&thirty_two_step_state),
                Some((
                    q.clone(),
                    app(b(), q.clone()),
                    arg16.clone(),
                    history32.clone(),
                )),
                "S route thirty-two-step return must match Lean",
            );
            let v1 = app(app(q.clone(), app(b(), q.clone())), arg16.clone());
            let w1 = app(app(q.clone(), arg16.clone()), v1.clone());
            let p1 = app(app(b(), Expr::S), app(b(), q.clone()));
            let c44 = app(p1.clone(), arg16.clone());
            let d44 = app(u.clone(), c44.clone());
            let history44: Vec<Expr> = [
                app(app(q.clone(), arg16.clone()), c44.clone()),
                app(u.clone(), v1.clone()),
                app(app(q.clone(), v1.clone()), app(u.clone(), v1.clone())),
                w1,
            ]
            .into_iter()
            .chain(history32)
            .collect();
            let mut forty_four_step_state = thirty_two_step_state;
            for _ in 0..12 {
                forty_four_step_state = lo_step(&forty_four_step_state)
                    .expect("S route forty-four-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&forty_four_step_state),
                Some((q.clone(), c44.clone(), d44.clone(), history44.clone())),
                "S route forty-four-step state must match the generic twelve-step recurrence",
            );
            let history46: Vec<Expr> = [
                d44.clone(),
                app(app(q.clone(), c44), d44),
            ]
            .into_iter()
            .chain(history44)
            .collect();
            let mut forty_six_step_state = forty_four_step_state;
            for _ in 0..2 {
                forty_six_step_state = lo_step(&forty_six_step_state)
                    .expect("S route forty-six-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&forty_six_step_state),
                Some((Expr::S, app(b(), q.clone()), arg16.clone(), history46.clone())),
                "S route forty-six-step state must match the archived-spine readback",
            );
            let next_next_seed = app(app(Expr::S, app(b(), q.clone())), arg16.clone());
            let e54 = app(app(q.clone(), arg16.clone()), next_next_seed.clone());
            let continuation54 = app(u.clone(), next_next_seed.clone());
            let argument54 = app(arg16.clone(), continuation54.clone());
            let history54: Vec<Expr> = [
                app(app(q.clone(), next_next_seed.clone()), continuation54.clone()),
                e54,
            ]
            .into_iter()
            .chain(history46)
            .collect();
            let mut fifty_four_step_state = forty_six_step_state;
            for _ in 0..8 {
                fifty_four_step_state = lo_step(&fifty_four_step_state)
                    .expect("S route fifty-four-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&fifty_four_step_state),
                Some((q.clone(), continuation54.clone(), argument54.clone(), history54.clone())),
                "S route fifty-four-step state must match the generic archived-seed recurrence",
            );
            let mut fifty_six_step_state = fifty_four_step_state;
            for _ in 0..2 {
                fifty_six_step_state = lo_step(&fifty_six_step_state)
                    .expect("S route fifty-six-step endpoint");
            }
            let history56: Vec<Expr> = [
                app(app(q.clone(), app(u.clone(), next_next_seed.clone())), argument54.clone()),
            ]
            .into_iter()
            .chain(history54)
            .collect();
            assert_eq!(
                decode_b06_call_input_any_tag(&fifty_six_step_state),
                Some((seed.clone(), next_next_seed.clone(), argument54.clone(), history56.clone())),
                "S route fifty-six-step state must match the exact B06 spine readback",
            );
            let mut fifty_eight_step_state = fifty_six_step_state;
            for _ in 0..2 {
                fifty_eight_step_state = lo_step(&fifty_eight_step_state)
                    .expect("S route fifty-eight-step endpoint");
            }
            let fifty_eight_decoded = decode_b06_call_input_any_tag(&fifty_eight_step_state);
            assert_eq!(
                fifty_eight_decoded,
                Some((
                    app(q.clone(), next_next_seed.clone()),
                    app(seed.clone(), next_next_seed.clone()),
                    argument54.clone(),
                    history56.clone(),
                )),
                "S route fifty-eight-step state must preserve the exact step-56 suffix",
            );
            assert_eq!(
                fifty_eight_decoded.as_ref().map(|(payload, continuation, argument, _)| (
                    payload.clone(), continuation.clone(), argument.clone(),
                )),
                Some((
                    app(q.clone(), next_next_seed.clone()),
                    app(seed.clone(), next_next_seed.clone()),
                    app(arg16.clone(), app(u.clone(), next_next_seed.clone())),
                )),
                "S route fifty-eight-step state must match its observed decoded fields",
            );
            assert_eq!(
                fifty_eight_decoded.as_ref().map(|(_, _, _, history)| history.len()),
                Some(33),
                "S route fifty-eight-step state must retain the 33-entry decoded history",
            );
            let payload58 = app(q.clone(), next_next_seed.clone());
            let continuation58 = app(seed.clone(), next_next_seed.clone());
            let argument58 = app(arg16.clone(), app(u.clone(), next_next_seed.clone()));
            let history58 = history56.clone();
            let history60: Vec<Expr> = [
                app(payload58.clone(), continuation58.clone()),
                argument58.clone(),
            ]
            .into_iter()
            .chain(history58)
            .collect();
            let mut sixty_step_state = fifty_eight_step_state;
            for _ in 0..2 {
                sixty_step_state = lo_step(&sixty_step_state)
                    .expect("S route sixty-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&sixty_step_state),
                Some((
                    q.clone(),
                    continuation58.clone(),
                    app(arg16.clone(), continuation58.clone()),
                    history60,
                )),
                "S route sixty-step state must match the stored-spine readback",
            );
            s_seed_sixty_step = true;
            let continuation60 = app(seed.clone(), next_next_seed.clone());
            let argument60 = app(arg16.clone(), continuation60.clone());
            let history62: Vec<Expr> = [
                argument60.clone(),
                app(app(q.clone(), continuation60.clone()), argument60.clone()),
            ]
            .into_iter()
            .chain(
                decode_b06_call_input_any_tag(&sixty_step_state)
                    .expect("S route sixty-step decoder")
                    .3,
            )
            .collect();
            let mut sixty_two_step_state = sixty_step_state;
            for _ in 0..2 {
                sixty_two_step_state = lo_step(&sixty_two_step_state)
                    .expect("S route sixty-two-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&sixty_two_step_state),
                Some((
                    tower(0),
                    q.clone(),
                    next_next_seed.clone(),
                    history62.clone(),
                )),
                "S route sixty-two-step state must match the tower-seed spine readback",
            );
            s_seed_sixty_two_step = true;
            let f70 = app(app(tower(0), q.clone()), next_next_seed.clone());
            let r70 = app(b(), Expr::S);
            let g70 = app(app(r70, next_next_seed.clone()), f70.clone());
            let a_f70 = app(arg16.clone(), f70.clone());
            let history70: Vec<Expr> = [
                a_f70.clone(),
                app(app(q.clone(), f70), a_f70),
                g70,
            ]
            .into_iter()
            .chain(history62.clone())
            .collect();
            let mut seventy_step_state = sixty_two_step_state;
            for _ in 0..8 {
                seventy_step_state = lo_step(&seventy_step_state)
                    .expect("S route seventy-step endpoint");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&seventy_step_state),
                Some((
                    q.clone(),
                    app(b(), q.clone()),
                    next_next_seed.clone(),
                    history70.clone(),
                )),
                "S route seventy-step state must match the A/q eight-step corridor",
            );
            s_seed_seventy_step = true;
            let mut seventy_two_probe = seventy_step_state;
            for _ in 0..2 {
                seventy_two_probe = lo_step(&seventy_two_probe)
                    .expect("S route step-72 probe");
            }
            let argument72 = app(app(q.clone(), app(b(), q.clone())), next_next_seed.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&seventy_two_probe),
                Some((
                    q.clone(),
                    next_next_seed.clone(),
                    argument72.clone(),
                    history70.clone(),
                )),
                "S route step-72 state must match the Bq payload recurrence",
            );
            s_seed_seventy_two_step = true;
            let history74 = history70.clone();
            let mut seventy_four_probe = seventy_two_probe;
            for _ in 0..2 {
                seventy_four_probe = lo_step(&seventy_four_probe)
                    .expect("S route step-74 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&seventy_four_probe),
                Some((
                    arg16.clone(),
                    argument72.clone(),
                    app(
                        app(q.clone(), next_next_seed.clone()),
                        argument72.clone(),
                    ),
                    history74,
                )),
                "S route step-74 state must match the stored S(Bq)a continuation rule",
            );
            s_seed_seventy_four_step = true;
            let argument74 = app(
                app(q.clone(), next_next_seed.clone()),
                argument72.clone(),
            );
            let mut seventy_six_probe = seventy_four_probe;
            for _ in 0..2 {
                seventy_six_probe = lo_step(&seventy_six_probe)
                    .expect("S route step-76 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&seventy_six_probe),
                Some((
                    app(q.clone(), argument72.clone()),
                    app(arg16.clone(), argument72.clone()),
                    argument74,
                    history70.clone(),
                )),
                "S route step-76 state must match the Bq-tag recurrence",
            );
            s_seed_seventy_six_step = true;
            let mut seventy_eight_probe = seventy_six_probe;
            for _ in 0..2 {
                seventy_eight_probe = lo_step(&seventy_eight_probe)
                    .expect("S route step-78 probe");
            }
            let step78_fields = decode_b06_call_input_any_tag(&seventy_eight_probe)
                .expect("S route step-78 state must remain decodable");
            assert_eq!(
                step78_fields,
                (
                    app(app(app(Expr::S, Expr::S), Expr::S), app(b(), q.clone())),
                    app(app(Expr::S, app(b(), q.clone())), arg16.clone()),
                    app(
                        arg16.clone(),
                        app(
                            app(q.clone(), app(b(), q.clone())),
                            app(app(Expr::S, app(b(), q.clone())), arg16.clone()),
                        ),
                    ),
                    step78_fields.3.clone(),
                ),
                "S route step-78 state must match the symbolic readback",
            );
            assert_eq!(step78_fields.3.len(), 42, "step-78 history length");
            let continuation78 = app(app(Expr::S, app(b(), q.clone())), arg16.clone());
            let payload78 = app(app(b(), Expr::S), app(b(), q.clone()));
            let mut eighty_step_probe = seventy_eight_probe;
            for _ in 0..2 {
                eighty_step_probe = lo_step(&eighty_step_probe)
                    .expect("S route step-80 probe");
            }
            let history80 = step78_fields.3.clone();
            let payload80 = app(q.clone(), continuation78.clone());
            let continuation80 = app(payload78, continuation78);
            let argument80 = step78_fields.2.clone();
            let history82: Vec<Expr> = [
                app(payload80.clone(), continuation80.clone()),
                argument80.clone(),
            ]
            .into_iter()
            .chain(history80)
            .collect();
            assert_eq!(
                decode_b06_call_input_any_tag(&eighty_step_probe),
                Some((
                    payload80.clone(),
                    continuation80.clone(),
                    argument80,
                    step78_fields.3.clone(),
                )),
                "S route step-80 state must match the Bq-tag recurrence",
            );
            println!("archive_wrapped_payload_step80\tdecoded=true\thistory_len=42");
            let mut eighty_two_probe = eighty_step_probe;
            for _ in 0..2 {
                eighty_two_probe = lo_step(&eighty_two_probe)
                    .expect("S route step-82 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&eighty_two_probe),
                Some((
                    q.clone(),
                    continuation80.clone(),
                    app(arg16.clone(), continuation80.clone()),
                    history82.clone(),
                )),
                "S route step-82 state must match the stored-spine tag recurrence",
            );
            assert_eq!(history82.len(), 44, "step-82 history length");
            println!("archive_wrapped_payload_step82\tdecoded=true\thistory_len=44");
            let argument82 = app(arg16.clone(), continuation80.clone());
            let history84: Vec<Expr> = [
                argument82.clone(),
                app(app(q.clone(), continuation80.clone()), argument82.clone()),
            ]
            .into_iter()
            .chain(history82)
            .collect();
            let mut eighty_four_probe = eighty_two_probe;
            for _ in 0..2 {
                eighty_four_probe = lo_step(&eighty_four_probe)
                    .expect("S route step-84 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&eighty_four_probe),
                Some((
                    Expr::S,
                    app(b(), q.clone()),
                    app(app(Expr::S, app(b(), q.clone())), arg16.clone()),
                    history84.clone(),
                )),
                "S route step-84 state must match the continuation-spine split",
            );
            assert_eq!(history84.len(), 46, "step-84 history length");
            println!("archive_wrapped_payload_step84\tdecoded=true\thistory_len=46");
            let b_term = app(app(Expr::S, app(b(), q.clone())), arg16.clone());
            let argument86 = app(app(Expr::S, app(b(), q.clone())), b_term.clone());
            let mut eighty_six_probe = eighty_four_probe;
            for _ in 0..2 {
                eighty_six_probe = lo_step(&eighty_six_probe)
                    .expect("S route step-86 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&eighty_six_probe),
                Some((q.clone(), b_term.clone(), argument86.clone(), history84.clone())),
                "S route step-86 state must match the Bq payload recurrence",
            );
            let argument88 = app(app(q.clone(), b_term.clone()), argument86.clone());
            let mut eighty_eight_probe = eighty_six_probe;
            for _ in 0..2 {
                eighty_eight_probe = lo_step(&eighty_eight_probe)
                    .expect("S route step-88 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&eighty_eight_probe),
                Some((arg16.clone(), argument86.clone(), argument88.clone(), history84.clone())),
                "S route step-88 state must match the stored-spine recurrence",
            );
            let mut ninety_step_probe = eighty_eight_probe;
            for _ in 0..2 {
                ninety_step_probe = lo_step(&ninety_step_probe)
                    .expect("S route step-90 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&ninety_step_probe),
                Some((
                    app(q.clone(), argument86.clone()),
                    app(arg16.clone(), argument86.clone()),
                    argument88.clone(),
                    history84.clone(),
                )),
                "S route step-90 state must match the Bq-tag recurrence",
            );
            let history92: Vec<Expr> = [
                app(
                    app(q.clone(), argument86.clone()),
                    app(arg16.clone(), argument86.clone()),
                ),
                argument88.clone(),
            ]
            .into_iter()
            .chain(history84)
            .collect();
            let mut ninety_two_probe = ninety_step_probe;
            for _ in 0..2 {
                ninety_two_probe = lo_step(&ninety_two_probe)
                    .expect("S route step-92 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&ninety_two_probe),
                Some((
                    q.clone(),
                    app(arg16.clone(), argument86.clone()),
                    app(
                        b_term.clone(),
                        app(arg16.clone(), argument86.clone()),
                    ),
                    history92.clone(),
                )),
                "S route step-92 state must match the stored-spine recurrence",
            );
            assert_eq!(history92.len(), 48, "step-92 history length");
            println!("archive_wrapped_payload_step92\tdecoded=true\thistory_len=48");
            let continuation92 = app(arg16.clone(), app(
                app(Expr::S, app(b(), q.clone())),
                b_term.clone(),
            ));
            let argument92 = app(b_term.clone(), continuation92.clone());
            let history94: Vec<Expr> = [
                app(
                    app(q.clone(), continuation92.clone()),
                    argument92.clone(),
                ),
            ]
            .into_iter()
            .chain(history92)
            .collect();
            let mut ninety_four_probe = ninety_two_probe;
            for _ in 0..2 {
                ninety_four_probe = lo_step(&ninety_four_probe)
                    .expect("S route step-94 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&ninety_four_probe),
                Some((u.clone(),
                    app(app(Expr::S, app(b(), q.clone())), b_term.clone()),
                    argument92.clone(),
                    history94.clone(),
                )),
                "S route step-94 state must match the continuation spine split",
            );
            assert_eq!(history94.len(), 49, "step-94 history length");
            println!("archive_wrapped_payload_step94\tdecoded=true\thistory_len=49");
            let c94 = app(app(Expr::S, app(b(), q.clone())), b_term.clone());
            let mut ninety_six_probe = ninety_four_probe;
            for _ in 0..2 {
                ninety_six_probe = lo_step(&ninety_six_probe)
                    .expect("S route step-96 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&ninety_six_probe),
                Some((
                    app(q.clone(), c94.clone()),
                    app(u.clone(), c94.clone()),
                    argument92.clone(),
                    history94.clone(),
                )),
                "S route step-96 state must match the Bq-tag recurrence",
            );
            let history98: Vec<Expr> = [
                app(app(q.clone(), c94.clone()), app(u.clone(), c94.clone())),
                argument92.clone(),
            ]
            .into_iter()
            .chain(history94)
            .collect();
            let mut ninety_eight_probe = ninety_six_probe;
            for _ in 0..2 {
                ninety_eight_probe = lo_step(&ninety_eight_probe)
                    .expect("S route step-98 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&ninety_eight_probe),
                Some((
                    q.clone(),
                    app(u.clone(), c94.clone()),
                    app(b_term.clone(), app(u.clone(), c94.clone())),
                    history98.clone(),
                )),
                "S route step-98 state must match the stored-spine tag recurrence",
            );
            assert_eq!(history98.len(), 51, "step-98 history length");
            println!("archive_wrapped_payload_step98\tdecoded=true\thistory_len=51");
            let continuation98 = app(u.clone(), c94.clone());
            let argument98 = app(b_term.clone(), continuation98.clone());
            let history100: Vec<Expr> = [
                app(
                    app(q.clone(), continuation98.clone()),
                    argument98.clone(),
                ),
            ]
            .into_iter()
            .chain(history98)
            .collect();
            let mut one_hundred_probe = ninety_eight_probe;
            for _ in 0..2 {
                one_hundred_probe = lo_step(&one_hundred_probe)
                    .expect("S route step-100 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_probe),
                Some((
                    seed.clone(),
                    c94.clone(),
                    argument98.clone(),
                    history100.clone(),
                )),
                "S route step-100 state must match the continuation spine split",
            );
            let mut one_hundred_two_probe = one_hundred_probe;
            for _ in 0..2 {
                one_hundred_two_probe = lo_step(&one_hundred_two_probe)
                    .expect("S route step-102 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_two_probe),
                Some((
                    app(q.clone(), c94.clone()),
                    app(seed.clone(), c94.clone()),
                    argument98.clone(),
                    history100.clone(),
                )),
                "S route step-102 state must match the Bq-tag recurrence",
            );
            let history104: Vec<Expr> = [
                app(
                    app(q.clone(), c94.clone()),
                    app(seed.clone(), c94.clone()),
                ),
                argument98.clone(),
            ]
            .into_iter()
            .chain(history100)
            .collect();
            let mut one_hundred_four_probe = one_hundred_two_probe;
            for _ in 0..2 {
                one_hundred_four_probe = lo_step(&one_hundred_four_probe)
                    .expect("S route step-104 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_four_probe),
                Some((
                    q.clone(),
                    app(seed.clone(), c94.clone()),
                    app(b_term.clone(), app(seed.clone(), c94.clone())),
                    history104.clone(),
                )),
                "S route step-104 state must match the stored-spine recurrence",
            );
            assert_eq!(history104.len(), 54, "step-104 history length");
            let exact_step104 = apply(
                Expr::S,
                [Expr::S, q.clone(), app(seed.clone(), c94.clone()), app(b_term.clone(), app(seed.clone(), c94.clone()))]
                    .into_iter()
                    .chain(history104.clone()),
            );
            assert_eq!(one_hundred_four_probe, exact_step104, "step-104 raw term must match Lean endpoint");
            println!("archive_wrapped_payload_step104\tdecoded=true\thistory_len=54\traw_exact=true");
            let mut one_hundred_six_probe = one_hundred_four_probe.clone();
            for _ in 0..2 {
                one_hundred_six_probe = lo_step(&one_hundred_six_probe)
                    .expect("S route step-106 probe");
            }
            let step106 = decode_b06_call_input_any_tag(&one_hundred_six_probe);
            let continuation104 = app(seed.clone(), c94.clone());
            let argument104 = app(b_term.clone(), continuation104.clone());
            let computed106 = app(app(q.clone(), continuation104), argument104.clone());
            let history106: Vec<Expr> = [argument104.clone(), computed106.clone()]
                .into_iter()
                .chain(history104.clone())
                .collect();
            assert_eq!(
                step106,
                Some((tower(0), q.clone(), c94.clone(), history106.clone())),
                "S route step-106 decoder fields and history must match Lean",
            );
            let exact_step106 = apply(
                Expr::S,
                [Expr::S, tower(0), q.clone(), c94.clone()]
                    .into_iter()
                    .chain(history106.clone()),
            );
            assert_eq!(one_hundred_six_probe, exact_step106, "step-106 raw term must match Lean endpoint");
            let mut one_hundred_eight_probe = one_hundred_six_probe.clone();
            for _ in 0..2 {
                one_hundred_eight_probe = lo_step(&one_hundred_eight_probe)
                    .expect("S route step-108 probe");
            }
            let argument108 = app(app(tower(0), q.clone()), c94.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_eight_probe),
                Some((app(b(), Expr::S), c94.clone(), argument108.clone(), history106.clone())),
                "S route step-108 decoder fields and history",
            );
            let exact_step108 = apply(
                Expr::S,
                [Expr::S, app(b(), Expr::S), c94.clone(), argument108.clone()]
                    .into_iter()
                    .chain(history106.clone()),
            );
            assert_eq!(one_hundred_eight_probe, exact_step108, "step-108 raw term must match derived endpoint");
            println!("archive_wrapped_payload_step108\tdecoded=true\thistory_len={}", history106.len());
            let mut one_hundred_ten_probe = one_hundred_eight_probe.clone();
            for _ in 0..2 {
                one_hundred_ten_probe = lo_step(&one_hundred_ten_probe)
                    .expect("S route step-110 probe");
            }
            let argument110 = app(app(app(b(), Expr::S), c94.clone()), argument108.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_ten_probe),
                Some((b_term.clone(), argument108.clone(), argument110.clone(), history106.clone())),
                "S route step-110 decoder fields and history",
            );
            let exact_step110 = apply(
                Expr::S,
                [app(b(), q.clone()), b_term.clone(), argument108.clone(), argument110.clone()]
                    .into_iter()
                    .chain(history106.clone()),
            );
            assert_eq!(one_hundred_ten_probe, exact_step110, "step-110 raw term must match derived endpoint");
            println!("archive_wrapped_payload_step110\\tdecoded=true\\thistory_len={}", history106.len());
            let mut one_hundred_twelve_probe = one_hundred_ten_probe.clone();
            for _ in 0..2 {
                one_hundred_twelve_probe = lo_step(&one_hundred_twelve_probe)
                    .expect("S route step-112 probe");
            }
            let payload112 = app(q.clone(), argument108.clone());
            let continuation112 = app(b_term.clone(), argument108.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_twelve_probe),
                Some((payload112.clone(), continuation112.clone(), argument110.clone(), history106.clone())),
                "S route step-112 decoder fields and history",
            );
            let exact_step112 = apply(
                Expr::S,
                [argument108.clone(), payload112.clone(), continuation112.clone(), argument110.clone()]
                    .into_iter()
                    .chain(history106.clone()),
            );
            assert_eq!(one_hundred_twelve_probe, exact_step112, "step-112 raw term must match Bq recurrence");
            println!("archive_wrapped_payload_step112\\tdecoded=true\\thistory_len={}", history106.len());
            let mut one_hundred_fourteen_probe = one_hundred_twelve_probe.clone();
            for _ in 0..2 {
                one_hundred_fourteen_probe = lo_step(&one_hundred_fourteen_probe)
                    .expect("S route step-114 probe");
            }
            let history114: Vec<Expr> = [
                continuation112.clone(),
                app(payload112.clone(), continuation112.clone()),
                argument110.clone(),
            ]
            .into_iter()
            .chain(history106.clone())
            .collect();
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_fourteen_probe),
                Some((q.clone(), app(b(), q.clone()), c94.clone(), history114.clone())),
                "S route step-114 decoder fields and history",
            );
            let exact_step114 = apply(
                Expr::S,
                [Expr::S, q.clone(), app(b(), q.clone()), c94.clone()]
                    .into_iter()
                    .chain(history114.clone()),
            );
            assert_eq!(one_hundred_fourteen_probe, exact_step114, "step-114 raw term must match A-spine rule");
            println!("archive_wrapped_payload_step114\\tdecoded=true\\thistory_len={}", history114.len());
            let mut one_hundred_sixteen_probe = one_hundred_fourteen_probe.clone();
            for _ in 0..2 {
                one_hundred_sixteen_probe = lo_step(&one_hundred_sixteen_probe)
                    .expect("S route step-116 probe");
            }
            let argument116 = app(app(q.clone(), app(b(), q.clone())), c94.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_sixteen_probe),
                Some((q.clone(), c94.clone(), argument116.clone(), history114.clone())),
                "S route step-116 fields and history",
            );
            let exact_step116 = apply(
                Expr::S,
                [Expr::S, q.clone(), c94.clone(), argument116.clone()]
                    .into_iter()
                    .chain(history114.clone()),
            );
            assert_eq!(one_hundred_sixteen_probe, exact_step116, "step-116 raw term must match Bq payload recurrence");
            println!("archive_wrapped_payload_step116\\tdecoded=true\\thistory_len={}", history114.len());
            let mut one_hundred_eighteen_probe = one_hundred_sixteen_probe.clone();
            for _ in 0..2 {
                one_hundred_eighteen_probe = lo_step(&one_hundred_eighteen_probe)
                    .expect("S route step-118 probe");
            }
            let argument118 = app(app(q.clone(), c94.clone()), argument116.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_eighteen_probe),
                Some((b_term.clone(), argument116.clone(), argument118.clone(), history114.clone())),
                "S route step-118 stored-cell fields and history",
            );
            let exact_step118 = apply(
                Expr::S,
                [app(b(), q.clone()), b_term.clone(), argument116.clone(), argument118.clone()]
                    .into_iter()
                    .chain(history114.clone()),
            );
            assert_eq!(one_hundred_eighteen_probe, exact_step118, "step-118 raw term must match stored-cell rule");
            println!("archive_wrapped_payload_step118\\tdecoded=true\\thistory_len={}", history114.len());
            let mut one_hundred_twenty_probe = one_hundred_eighteen_probe.clone();
            for _ in 0..2 {
                one_hundred_twenty_probe = lo_step(&one_hundred_twenty_probe)
                    .expect("S route step-120 probe");
            }
            let payload120 = app(q.clone(), argument116.clone());
            let continuation120 = app(b_term.clone(), argument116.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_twenty_probe),
                Some((payload120.clone(), continuation120.clone(), argument118.clone(), history114.clone())),
                "S route step-120 Bq dispatch and history",
            );
            let exact_step120 = apply(
                Expr::S,
                [argument116.clone(), payload120.clone(), continuation120.clone(), argument118.clone()]
                    .into_iter()
                    .chain(history114.clone()),
            );
            assert_eq!(one_hundred_twenty_probe, exact_step120, "step-120 raw term must match Bq tag recurrence");
            println!("archive_wrapped_payload_step120\\tdecoded=true\\thistory_len={}", history114.len());
            let mut one_hundred_twenty_two_probe = one_hundred_twenty_probe.clone();
            for _ in 0..2 {
                one_hundred_twenty_two_probe = lo_step(&one_hundred_twenty_two_probe)
                    .expect("S route step-122 probe");
            }
            let payload122 = app(app(b(), Expr::S), app(b(), q.clone()));
            let continuation122 = c94.clone();
            let history122: Vec<Expr> = [
                app(payload120.clone(), continuation120.clone()),
                argument118.clone(),
            ]
            .into_iter()
            .chain(history114.clone())
            .collect();
            let decoded122 = decode_b06_call_input_any_tag(&one_hundred_twenty_two_probe);
            if let Some((actual_payload, actual_continuation, actual_argument, actual_history)) = &decoded122 {
                println!("archive_wrapped_payload_step122_equalities\\tpayload={}\\tcontinuation={}\\targument={}\\thistory={}\\tactual_history={}\\texpected_history={}", actual_payload == &payload122, actual_continuation == &continuation122, actual_argument == &continuation120, actual_history == &history122, actual_history.len(), history122.len());
            }
            println!("archive_wrapped_payload_step122_actual\\tfields={:?}", decoded122.as_ref().map(|(payload, continuation, argument, history)| (
                pretty_labeled(payload, &[("q", &q), ("Bq", &app(b(), q.clone())), ("c", &c94), ("arg116", &argument116)], 8),
                pretty_labeled(continuation, &[("q", &q), ("Bq", &app(b(), q.clone())), ("c", &c94), ("arg116", &argument116)], 8),
                pretty_labeled(argument, &[("q", &q), ("Bq", &app(b(), q.clone())), ("c", &c94), ("arg116", &argument116)], 8),
                history.len(),
            )));
            assert_eq!(
                decoded122,
                Some((payload122.clone(), continuation122.clone(), continuation120.clone(), history122.clone())),
                "S route step-122 spine split and history",
            );
            let exact_step122 = apply(
                Expr::S,
                [app(b(), q.clone()), payload122.clone(), continuation122.clone(), continuation120.clone()]
                    .into_iter()
                    .chain(history122.clone()),
            );
            assert_eq!(one_hundred_twenty_two_probe, exact_step122, "step-122 raw term must match spine split");
            println!("archive_wrapped_payload_step122\\tdecoded=true\\thistory_len={}", history122.len());
            let mut one_hundred_twenty_four_probe = one_hundred_twenty_two_probe.clone();
            for _ in 0..2 {
                one_hundred_twenty_four_probe = lo_step(&one_hundred_twenty_four_probe)
                    .expect("S route step-124 probe");
            }
            let payload124 = app(q.clone(), c94.clone());
            let continuation124 = app(payload122.clone(), c94.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_twenty_four_probe),
                Some((payload124.clone(), continuation124.clone(), continuation120.clone(), history122.clone())),
                "S route step-124 Bq-tag fields and history",
            );
            let exact_step124 = apply(
                Expr::S,
                [c94.clone(), payload124, continuation124.clone(), continuation120.clone()]
                    .into_iter()
                    .chain(history122.clone()),
            );
            assert_eq!(one_hundred_twenty_four_probe, exact_step124, "step-124 raw term must match Bq tag rule");
            println!("archive_wrapped_payload_step124\\tdecoded=true\\thistory_len={}", history122.len());
            let mut one_hundred_twenty_six_probe = one_hundred_twenty_four_probe.clone();
            for _ in 0..2 {
                one_hundred_twenty_six_probe = lo_step(&one_hundred_twenty_six_probe)
                    .expect("S route step-126 probe");
            }
            let continuation126 = app(payload122.clone(), c94.clone());
            let argument126 = app(b_term.clone(), continuation126.clone());
            let history126: Vec<Expr> = [
                app(app(q.clone(), c94.clone()), continuation126.clone()),
                continuation120.clone(),
            ]
            .into_iter()
            .chain(history122.clone())
            .collect();
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_twenty_six_probe),
                Some((q.clone(), continuation126.clone(), argument126.clone(), history126.clone())),
                "S route step-126 stored-cell fields and history",
            );
            let exact_step126 = apply(
                Expr::S,
                [Expr::S, q.clone(), continuation126.clone(), argument126.clone()]
                    .into_iter()
                    .chain(history126.clone()),
            );
            assert_eq!(one_hundred_twenty_six_probe, exact_step126, "step-126 raw term must match stored-cell recurrence");
            println!("archive_wrapped_payload_step126\\tdecoded=true\\thistory_len={}", history126.len());
            let mut one_hundred_twenty_eight_probe = one_hundred_twenty_six_probe.clone();
            for _ in 0..2 {
                one_hundred_twenty_eight_probe = lo_step(&one_hundred_twenty_eight_probe)
                    .expect("S route step-128 probe");
            }
            let history128: Vec<Expr> = [
                argument126.clone(),
                app(app(q.clone(), continuation126.clone()), argument126.clone()),
            ]
            .into_iter()
            .chain(history126.clone())
            .collect();
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_twenty_eight_probe),
                Some((Expr::S, app(b(), q.clone()), c94.clone(), history128.clone())),
                "S route step-128 continuation-spine fields and history",
            );
            let exact_step128 = apply(
                Expr::S,
                [Expr::S, Expr::S, app(b(), q.clone()), c94.clone()]
                    .into_iter()
                    .chain(history128.clone()),
            );
            assert_eq!(one_hundred_twenty_eight_probe, exact_step128, "step-128 raw term must match continuation-spine theorem");
            println!("archive_wrapped_payload_step128\\tdecoded=true\\thistory_len={}", history128.len());
            let mut one_hundred_thirty_probe = one_hundred_twenty_eight_probe.clone();
            for _ in 0..2 {
                one_hundred_thirty_probe = lo_step(&one_hundred_thirty_probe)
                    .expect("S route step-130 probe");
            }
            let argument130 = app(app(Expr::S, app(b(), q.clone())), c94.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_thirty_probe),
                Some((q.clone(), c94.clone(), argument130.clone(), history128.clone())),
                "S route step-130 Bq-payload fields",
            );
            let exact_step130 = apply(
                Expr::S,
                [Expr::S, q.clone(), c94.clone(), argument130.clone()]
                    .into_iter()
                    .chain(history128.clone()),
            );
            assert_eq!(one_hundred_thirty_probe, exact_step130, "step-130 raw term must match Bq-payload recurrence");
            println!("archive_wrapped_payload_step130\\tdecoded=true\\thistory_len={}", history128.len());
            let mut one_hundred_thirty_two_probe = one_hundred_thirty_probe.clone();
            for _ in 0..2 {
                one_hundred_thirty_two_probe = lo_step(&one_hundred_thirty_two_probe)
                    .expect("S route step-132 probe");
            }
            let argument132 = app(app(q.clone(), c94.clone()), argument130.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_thirty_two_probe),
                Some((b_term.clone(), argument130.clone(), argument132.clone(), history128.clone())),
                "S route step-132 stored-cell fields",
            );
            let exact_step132 = apply(
                Expr::S,
                [app(b(), q.clone()), b_term.clone(), argument130.clone(), argument132.clone()]
                    .into_iter()
                    .chain(history128.clone()),
            );
            assert_eq!(one_hundred_thirty_two_probe, exact_step132, "step-132 raw term must match S(Bq) continuation rule");
            println!("archive_wrapped_payload_step132\\tdecoded=true\\thistory_len={}", history128.len());
            let mut one_hundred_thirty_four_probe = one_hundred_thirty_two_probe.clone();
            for _ in 0..2 {
                one_hundred_thirty_four_probe = lo_step(&one_hundred_thirty_four_probe)
                    .expect("S route step-134 probe");
            }
            let payload134 = app(q.clone(), argument130.clone());
            let continuation134 = app(b_term.clone(), argument130.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_thirty_four_probe),
                Some((payload134.clone(), continuation134.clone(), argument132.clone(), history128.clone())),
                "S route step-134 Bq-tag fields",
            );
            let exact_step134 = apply(
                Expr::S,
                [argument130.clone(), payload134.clone(), continuation134.clone(), argument132.clone()]
                    .into_iter()
                    .chain(history128.clone()),
            );
            assert_eq!(one_hundred_thirty_four_probe, exact_step134, "step-134 raw term must match Bq-tag recurrence");
            println!("archive_wrapped_payload_step134\\tdecoded=true\\thistory_len={}", history128.len());
            let mut one_hundred_thirty_six_probe = one_hundred_thirty_four_probe.clone();
            for _ in 0..2 {
                one_hundred_thirty_six_probe = lo_step(&one_hundred_thirty_six_probe)
                    .expect("S route step-136 probe");
            }
            let argument136 = app(c94.clone(), continuation134.clone());
            let history136: Vec<Expr> = [
                app(payload134.clone(), continuation134.clone()),
                argument132.clone(),
            ]
            .into_iter()
            .chain(history128.clone())
            .collect();
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_thirty_six_probe),
                Some((q.clone(), continuation134.clone(), argument136.clone(), history136.clone())),
                "S route step-136 S(Bq) cell-tag fields and history",
            );
            let exact_step136 = apply(
                Expr::S,
                [Expr::S, q.clone(), continuation134.clone(), argument136.clone()]
                    .into_iter()
                    .chain(history136.clone()),
            );
            assert_eq!(one_hundred_thirty_six_probe, exact_step136, "step-136 raw term must match S(Bq) cell rule");
            println!("archive_wrapped_payload_step136\\tdecoded=true\\thistory_len={}", history136.len());
            let mut one_hundred_thirty_eight_probe = one_hundred_thirty_six_probe.clone();
            for _ in 0..2 {
                one_hundred_thirty_eight_probe = lo_step(&one_hundred_thirty_eight_probe)
                    .expect("S route step-138 probe");
            }
            let history138: Vec<Expr> = [
                app(app(q.clone(), continuation134.clone()), argument136.clone()),
            ]
            .into_iter()
            .chain(history136.clone())
            .collect();
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_thirty_eight_probe),
                Some((arg16.clone(), argument130.clone(), argument136.clone(), history138.clone())),
                "S route step-138 S-control readback and history",
            );
            let exact_step138 = apply(
                Expr::S,
                [app(b(), q.clone()), arg16.clone(), argument130.clone(), argument136.clone()]
                    .into_iter()
                    .chain(history138.clone()),
            );
            assert_eq!(one_hundred_thirty_eight_probe, exact_step138, "step-138 raw term must match the S-control readback");
            println!("archive_wrapped_payload_step138\tdecoded=true\thistory_len={}", history138.len());
            let mut one_hundred_forty_probe = one_hundred_thirty_eight_probe.clone();
            for _ in 0..2 {
                one_hundred_forty_probe = lo_step(&one_hundred_forty_probe)
                    .expect("S route step-140 probe");
            }
            let payload140 = app(q.clone(), argument130.clone());
            let continuation140 = app(arg16.clone(), argument130.clone());
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_forty_probe),
                Some((payload140.clone(), continuation140.clone(), argument136.clone(), history138.clone())),
                "S route step-140 Bq-tag recurrence fields",
            );
            let exact_step140 = apply(
                Expr::S,
                [argument130.clone(), payload140.clone(), continuation140.clone(), argument136.clone()]
                    .into_iter()
                    .chain(history138.clone()),
            );
            assert_eq!(one_hundred_forty_probe, exact_step140, "step-140 raw term must match Bq-tag recurrence");
            println!("archive_wrapped_payload_step140\tdecoded=true\thistory_len={}", history138.len());
            let history142: Vec<Expr> = [
                app(payload140.clone(), continuation140.clone()),
                argument136.clone(),
            ]
            .into_iter()
            .chain(history138.clone())
            .collect();
            let argument142 = app(c94.clone(), continuation140.clone());
            let mut one_hundred_forty_two_probe = one_hundred_forty_probe.clone();
            for _ in 0..2 {
                one_hundred_forty_two_probe = lo_step(&one_hundred_forty_two_probe)
                    .expect("S route step-142 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_forty_two_probe),
                Some((q.clone(), continuation140.clone(), argument142.clone(), history142.clone())),
                "S route step-142 S(Bq)-cell tag readback",
            );
            let exact_step142 = apply(
                Expr::S,
                [Expr::S, q.clone(), continuation140.clone(), argument142.clone()]
                    .into_iter()
                    .chain(history142.clone()),
            );
            assert_eq!(one_hundred_forty_two_probe, exact_step142, "step-142 raw term must match S(Bq)-cell tag rule");
            println!("archive_wrapped_payload_step142\\tdecoded=true\\thistory_len={}", history142.len());
            let continuation146 = app(u.clone(), argument130.clone());
            let history146: Vec<Expr> = [
                app(app(q.clone(), continuation140.clone()), argument142.clone()),
            ]
            .into_iter()
            .chain(history142.clone())
            .collect();
            let mut one_hundred_forty_six_probe = one_hundred_forty_two_probe.clone();
            for _ in 0..4 {
                one_hundred_forty_six_probe = lo_step(&one_hundred_forty_six_probe)
                    .expect("S route step-146 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_forty_six_probe),
                Some((app(q.clone(), argument130.clone()), continuation146.clone(), argument142.clone(), history146.clone())),
                "S route step-146 stored-continuation readback",
            );
            let exact_step146 = apply(
                Expr::S,
                [argument130.clone(), app(q.clone(), argument130.clone()), continuation146.clone(), argument142.clone()]
                    .into_iter()
                    .chain(history146.clone()),
            );
            assert_eq!(one_hundred_forty_six_probe, exact_step146, "step-146 raw term must match the stored-continuation recurrence");
            println!("archive_wrapped_payload_step146\\tdecoded=true\\thistory_len={}", history146.len());
            let history148: Vec<Expr> = [
                app(app(q.clone(), argument130.clone()), continuation146.clone()),
                argument142.clone(),
            ]
            .into_iter()
            .chain(history146.clone())
            .collect();
            let argument148 = app(c94.clone(), continuation146.clone());
            let mut one_hundred_forty_eight_probe = one_hundred_forty_six_probe.clone();
            for _ in 0..2 {
                one_hundred_forty_eight_probe = lo_step(&one_hundred_forty_eight_probe)
                    .expect("S route step-148 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_forty_eight_probe),
                Some((q.clone(), continuation146.clone(), argument148.clone(), history148.clone())),
                "S route step-148 S(Bq)-cell tag readback",
            );
            let exact_step148 = apply(
                Expr::S,
                [Expr::S, q.clone(), continuation146.clone(), argument148.clone()]
                    .into_iter()
                    .chain(history148.clone()),
            );
            assert_eq!(one_hundred_forty_eight_probe, exact_step148, "step-148 raw term must match S(Bq)-cell tag rule");
            println!("archive_wrapped_payload_step148\\tdecoded=true\\thistory_len={}", history148.len());
            let computed150 = app(app(q.clone(), continuation146.clone()), argument148.clone());
            let mut one_hundred_fifty_probe = one_hundred_forty_eight_probe.clone();
            for _ in 0..2 {
                one_hundred_fifty_probe = lo_step(&one_hundred_fifty_probe)
                    .expect("S route step-150 probe");
            }
            let exact_step150 = apply(
                continuation146.clone(),
                [argument148.clone(), computed150.clone()]
                    .into_iter()
                    .chain(history148.clone()),
            );
            assert_eq!(one_hundred_fifty_probe, exact_step150, "step-150 raw term must match S-control contraction");
            let fields150 = decode_b06_call_input_any_tag(&one_hundred_fifty_probe)
                .expect("S route step-150 remains in the widened call grammar");
            let history150: Vec<Expr> = [computed150.clone()]
                .into_iter()
                .chain(history148.clone())
                .collect();
            assert_eq!(
                fields150,
                (seed.clone(), argument130.clone(), argument148.clone(), history150.clone()),
                "S route step-150 stored S(Bq) continuation readback",
            );
            println!(
                "archive_wrapped_payload_step150\\tdecoded=true\\thistory_len={}\\tpayload_leaves={}\\tcontinuation_leaves={}\\targument_leaves={}",
                history150.len(), leaves(&fields150.0), leaves(&fields150.1), leaves(&fields150.2),
            );
            let payload152 = app(q.clone(), argument130.clone());
            let continuation152 = app(seed.clone(), argument130.clone());
            let mut one_hundred_fifty_two_probe = one_hundred_fifty_probe.clone();
            for _ in 0..2 {
                one_hundred_fifty_two_probe = lo_step(&one_hundred_fifty_two_probe)
                    .expect("S route step-152 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_fifty_two_probe),
                Some((payload152.clone(), continuation152.clone(), argument148.clone(), history150.clone())),
                "S route step-152 Bq-tag recurrence fields",
            );
            let exact_step152 = apply(
                Expr::S,
                [argument130.clone(), payload152.clone(), continuation152.clone(), argument148.clone()]
                    .into_iter()
                    .chain(history150.clone()),
            );
            assert_eq!(one_hundred_fifty_two_probe, exact_step152, "step-152 raw term must match Bq-tag recurrence");
            println!("archive_wrapped_payload_step152\\tdecoded=true\\thistory_len={}", history150.len());
            let history154: Vec<Expr> = [
                app(payload152.clone(), continuation152.clone()),
                argument148.clone(),
            ]
            .into_iter()
            .chain(history150.clone())
            .collect();
            let argument154 = app(c94.clone(), continuation152.clone());
            let mut one_hundred_fifty_four_probe = one_hundred_fifty_two_probe.clone();
            for _ in 0..2 {
                one_hundred_fifty_four_probe = lo_step(&one_hundred_fifty_four_probe)
                    .expect("S route step-154 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_fifty_four_probe),
                Some((q.clone(), continuation152.clone(), argument154.clone(), history154.clone())),
                "S route step-154 S(Bq)-cell tag readback",
            );
            let exact_step154 = apply(
                Expr::S,
                [Expr::S, q.clone(), continuation152.clone(), argument154.clone()]
                    .into_iter()
                    .chain(history154.clone()),
            );
            assert_eq!(one_hundred_fifty_four_probe, exact_step154, "step-154 raw term must match S(Bq)-cell tag rule");
            println!("archive_wrapped_payload_step154\\tdecoded=true\\thistory_len={}", history154.len());
            let computed156 = app(app(q.clone(), continuation152.clone()), argument154.clone());
            let history156: Vec<Expr> = [argument154.clone(), computed156.clone()]
                .into_iter()
                .chain(history154.clone())
                .collect();
            let mut one_hundred_fifty_six_probe = one_hundred_fifty_four_probe.clone();
            for _ in 0..2 {
                one_hundred_fifty_six_probe = lo_step(&one_hundred_fifty_six_probe)
                    .expect("S route step-156 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_fifty_six_probe),
                Some((tower(0), q.clone(), argument130.clone(), history156.clone())),
                "S route step-156 seed-spine readback",
            );
            let exact_step156 = apply(
                continuation152.clone(),
                [argument154.clone(), computed156]
                    .into_iter()
                    .chain(history154.clone()),
            );
            assert_eq!(one_hundred_fifty_six_probe, exact_step156, "step-156 raw term must match continuation spine split");
            println!("archive_wrapped_payload_step156\\tdecoded=true\\thistory_len={}", history156.len());
            let computed158 = app(app(tower(0), q.clone()), argument130.clone());
            let mut one_hundred_fifty_eight_probe = one_hundred_fifty_six_probe.clone();
            for _ in 0..2 {
                one_hundred_fifty_eight_probe = lo_step(&one_hundred_fifty_eight_probe)
                    .expect("S route step-158 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_fifty_eight_probe),
                Some((app(b(), Expr::S), argument130.clone(), computed158.clone(), history156.clone())),
                "S route step-158 nested-B payload readback",
            );
            let exact_step158 = apply(
                Expr::S,
                [Expr::S, app(b(), Expr::S), argument130.clone(), computed158.clone()]
                    .into_iter()
                    .chain(history156.clone()),
            );
            assert_eq!(one_hundred_fifty_eight_probe, exact_step158, "step-158 raw term must match B(BS) control split");
            println!("archive_wrapped_payload_step158\\tdecoded=true\\thistory_len={}", history156.len());
            let argument160 = app(app(app(b(), Expr::S), argument130.clone()), computed158.clone());
            let mut one_hundred_sixty_probe = one_hundred_fifty_eight_probe.clone();
            for _ in 0..2 {
                one_hundred_sixty_probe = lo_step(&one_hundred_sixty_probe)
                    .expect("S route step-160 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_sixty_probe),
                Some((c94.clone(), computed158.clone(), argument160.clone(), history156.clone())),
                "S route step-160 S(BS)-cell continuation readback",
            );
            let exact_step160 = apply(
                Expr::S,
                [app(b(), q.clone()), c94.clone(), computed158.clone(), argument160.clone()]
                    .into_iter()
                    .chain(history156.clone()),
            );
            assert_eq!(one_hundred_sixty_probe, exact_step160, "step-160 raw term must match the S-control continuation rule");
            println!("archive_wrapped_payload_step160\\tdecoded=true\\thistory_len={}", history156.len());
            let payload162 = app(q.clone(), computed158.clone());
            let continuation162 = app(c94.clone(), computed158.clone());
            let mut one_hundred_sixty_two_probe = one_hundred_sixty_probe.clone();
            for _ in 0..2 {
                one_hundred_sixty_two_probe = lo_step(&one_hundred_sixty_two_probe)
                    .expect("S route step-162 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_sixty_two_probe),
                Some((payload162.clone(), continuation162.clone(), argument160.clone(), history156.clone())),
                "S route step-162 Bq-tag recurrence readback",
            );
            let exact_step162 = apply(
                Expr::S,
                [computed158.clone(), payload162.clone(), continuation162.clone(), argument160.clone()]
                    .into_iter()
                    .chain(history156.clone()),
            );
            assert_eq!(one_hundred_sixty_two_probe, exact_step162, "step-162 raw term must match Bq-tag recurrence");
            println!("archive_wrapped_payload_step162\\tdecoded=true\\thistory_len={}", history156.len());
            let history164: Vec<Expr> = [
                continuation162.clone(),
                app(payload162.clone(), continuation162.clone()),
                argument160.clone(),
            ]
            .into_iter()
            .chain(history156.clone())
            .collect();
            let continuation164 = app(b(), q.clone());
            let mut one_hundred_sixty_four_probe = one_hundred_sixty_two_probe.clone();
            for _ in 0..2 {
                one_hundred_sixty_four_probe = lo_step(&one_hundred_sixty_four_probe)
                    .expect("S route step-164 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_sixty_four_probe),
                Some((q.clone(), continuation164.clone(), argument130.clone(), history164.clone())),
                "S route step-164 A-q tag spine readback",
            );
            let exact_step164 = apply(
                Expr::S,
                [Expr::S, q.clone(), continuation164, argument130.clone(), continuation162.clone(),
                    app(payload162.clone(), continuation162.clone()), argument160.clone()]
                    .into_iter()
                    .chain(history156.clone()),
            );
            assert_eq!(one_hundred_sixty_four_probe, exact_step164, "step-164 raw term must match the A-q tag split");
            println!("archive_wrapped_payload_step164\\tdecoded=true\\thistory_len={}", history164.len());
            let mut one_hundred_sixty_six_probe = one_hundred_sixty_four_probe.clone();
            for _ in 0..2 {
                one_hundred_sixty_six_probe = lo_step(&one_hundred_sixty_six_probe)
                    .expect("S route step-166 probe");
            }
            let decoded166 = decode_b06_call_input_any_tag(&one_hundred_sixty_six_probe);
            let argument166 = app(app(q.clone(), app(b(), q.clone())), argument130.clone());
            assert_eq!(decoded166, Some((q.clone(), argument130.clone(), argument166.clone(), history164.clone())));
            let exact_step166 = apply(
                Expr::S,
                [Expr::S, q.clone(), argument130.clone(), argument166.clone()]
                    .into_iter()
                    .chain(history164.clone()),
            );
            assert_eq!(one_hundred_sixty_six_probe, exact_step166, "step-166 raw term must match the nested q-split");
            println!("archive_wrapped_payload_step166\\tdecoded=true\\thistory_len={}", history164.len());
            let argument168 = app(app(q.clone(), argument130.clone()), argument166.clone());
            let mut one_hundred_sixty_eight_probe = one_hundred_sixty_six_probe.clone();
            for _ in 0..2 {
                one_hundred_sixty_eight_probe = lo_step(&one_hundred_sixty_eight_probe)
                    .expect("S route step-168 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_sixty_eight_probe),
                Some((c94.clone(), argument166.clone(), argument168.clone(), history164.clone())),
                "S route step-168 stored S(Bq)-cell readback",
            );
            let exact_step168 = apply(
                Expr::S,
                [app(b(), q.clone()), c94.clone(), argument166.clone(), argument168.clone()]
                    .into_iter()
                    .chain(history164.clone()),
            );
            assert_eq!(one_hundred_sixty_eight_probe, exact_step168, "step-168 raw term must match the S(Bq)-cell rule");
            println!("archive_wrapped_payload_step168\\tdecoded=true\\thistory_len={}", history164.len());
            let payload170 = app(q.clone(), argument166.clone());
            let continuation170 = app(c94.clone(), argument166.clone());
            let mut one_hundred_seventy_probe = one_hundred_sixty_eight_probe.clone();
            for _ in 0..2 {
                one_hundred_seventy_probe = lo_step(&one_hundred_seventy_probe)
                    .expect("S route step-170 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_seventy_probe),
                Some((payload170.clone(), continuation170.clone(), argument168.clone(), history164.clone())),
                "S route step-170 Bq-tag recurrence readback",
            );
            let exact_step170 = apply(
                Expr::S,
                [argument166.clone(), payload170.clone(), continuation170.clone(), argument168.clone()]
                    .into_iter()
                    .chain(history164.clone()),
            );
            assert_eq!(one_hundred_seventy_probe, exact_step170, "step-170 raw term must match the Bq recurrence");
            println!("archive_wrapped_payload_step170\\tdecoded=true\\thistory_len={}", history164.len());
            let mut one_hundred_seventy_two_probe = one_hundred_seventy_probe.clone();
            for _ in 0..2 {
                one_hundred_seventy_two_probe = lo_step(&one_hundred_seventy_two_probe)
                    .expect("S route step-172 probe");
            }
            let decoded172 = decode_b06_call_input_any_tag(&one_hundred_seventy_two_probe);
            let history172: Vec<Expr> = [
                app(payload170.clone(), continuation170.clone()),
                argument168.clone(),
            ].into_iter().chain(history164.clone()).collect();
            let payload172 = app(app(b(), Expr::S), app(b(), q.clone()));
            assert_eq!(
                decoded172,
                Some((payload172.clone(), argument130.clone(), continuation170.clone(), history172.clone())),
                "S route step-172 active-tag spine readback",
            );
            let exact_step172 = apply(
                Expr::S,
                [app(b(), q.clone()), payload172.clone(), argument130.clone(), continuation170.clone(),
                    app(payload170.clone(), continuation170.clone()), argument168.clone()]
                    .into_iter().chain(history164.clone()),
            );
            assert_eq!(one_hundred_seventy_two_probe, exact_step172, "step-172 raw term must match active-tag split");
            println!("archive_wrapped_payload_step172\\tdecoded=true\\thistory_len={}", history172.len());
            let mut one_hundred_seventy_four_probe = one_hundred_seventy_two_probe.clone();
            for _ in 0..2 {
                one_hundred_seventy_four_probe = lo_step(&one_hundred_seventy_four_probe)
                    .expect("S route step-174 probe");
            }
            let decoded174 = decode_b06_call_input_any_tag(&one_hundred_seventy_four_probe);
            assert_eq!(
                decoded174,
                Some((app(q.clone(), argument130.clone()),
                    app(payload172.clone(), argument130.clone()),
                    continuation170.clone(), history172.clone())),
                "S route step-174 Bq-tag recurrence readback",
            );
            let exact_step174 = apply(
                Expr::S,
                [argument130.clone(), app(q.clone(), argument130.clone()),
                    app(payload172.clone(), argument130.clone()), continuation170.clone()]
                    .into_iter().chain(history172.clone()),
            );
            assert_eq!(one_hundred_seventy_four_probe, exact_step174, "step-174 raw term must match Bq recurrence");
            println!("archive_wrapped_payload_step174\\tdecoded=true\\thistory_len={}", history172.len());
            let payload174 = app(q.clone(), argument130.clone());
            let continuation174 = app(payload172.clone(), argument130.clone());
            let argument174 = continuation170.clone();
            let history176: Vec<Expr> = [
                app(payload174.clone(), continuation174.clone()),
                argument174.clone(),
            ].into_iter().chain(history172.clone()).collect();
            let argument176 = app(c94.clone(), continuation174.clone());
            let mut one_hundred_seventy_six_probe = one_hundred_seventy_four_probe.clone();
            for _ in 0..2 {
                one_hundred_seventy_six_probe = lo_step(&one_hundred_seventy_six_probe)
                    .expect("S route step-176 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_seventy_six_probe),
                Some((q.clone(), continuation174.clone(), argument176.clone(), history176.clone())),
                "S route step-176 S(Bq)-cell tag readback",
            );
            let exact_step176 = apply(
                Expr::S,
                [Expr::S, q.clone(), continuation174.clone(), argument176.clone(),
                    app(payload174.clone(), continuation174.clone()), argument174.clone()]
                    .into_iter().chain(history172.clone()),
            );
            assert_eq!(one_hundred_seventy_six_probe, exact_step176, "step-176 raw term must match the S(Bq)-cell rule");
            println!("archive_wrapped_payload_step176\\tdecoded=true\\thistory_len={}", history176.len());
            let history178: Vec<Expr> = [
                argument176.clone(),
                app(app(q.clone(), continuation174.clone()), argument176.clone()),
            ].into_iter().chain(history176.clone()).collect();
            let mut one_hundred_seventy_eight_probe = one_hundred_seventy_six_probe.clone();
            for _ in 0..2 {
                one_hundred_seventy_eight_probe = lo_step(&one_hundred_seventy_eight_probe)
                    .expect("S route step-178 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_seventy_eight_probe),
                Some((Expr::S, app(b(), q.clone()), argument130.clone(), history178.clone())),
                "S route step-178 continuation spine readback",
            );
            let exact_step178 = apply(
                Expr::S,
                [Expr::S, Expr::S, app(b(), q.clone()), argument130.clone(),
                    argument176.clone(), app(app(q.clone(), continuation174.clone()), argument176.clone())]
                    .into_iter().chain(history176.clone()),
            );
            assert_eq!(one_hundred_seventy_eight_probe, exact_step178, "step-178 raw term must match the four-argument continuation spine");
            println!("archive_wrapped_payload_step178\\tdecoded=true\\thistory_len={}", history178.len());
            let b178 = argument130.clone();
            let c178 = app(app(Expr::S, app(b(), q.clone())), b178.clone());
            let e178 = app(app(q.clone(), b178.clone()), c178.clone());
            let payload186 = app(c94.clone(), c178.clone());
            let argument186 = app(b178.clone(), payload186.clone());
            let history186: Vec<Expr> = [
                app(app(q.clone(), c178.clone()), payload186.clone()),
                e178.clone(),
            ].into_iter().chain(history178.clone()).collect();
            let mut one_hundred_eighty_six_probe = one_hundred_seventy_eight_probe.clone();
            for _ in 0..8 {
                one_hundred_eighty_six_probe = lo_step(&one_hundred_eighty_six_probe)
                    .expect("S route step-186 probe");
            }
            assert_eq!(
                decode_b06_call_input_any_tag(&one_hundred_eighty_six_probe),
                Some((q.clone(), payload186.clone(), argument186.clone(), history186.clone())),
                "S route step-186 stored-spine macro readback",
            );
            let exact_step186 = apply(
                Expr::S,
                [Expr::S, q.clone(), payload186.clone(), argument186.clone()]
                    .into_iter().chain(history186.clone()),
            );
            assert_eq!(one_hundred_eighty_six_probe, exact_step186, "step-186 raw term must match the stored-spine macro");
            println!("archive_wrapped_payload_step186\\tdecoded=true\\thistory_len={}", history186.len());
            let mut cell_ladder_state = one_hundred_eighty_six_probe.clone();
            let mut ladder_cell = c94.clone();
            let mut ladder_history = history186.clone();
            let mut ladder_argument = argument186.clone();
            for (next_cell, endpoint) in [
                (b_term.clone(), 192usize),
                (arg16.clone(), 198usize),
                (u.clone(), 204usize),
                (seed.clone(), 210usize),
            ] {
                let continuation = app(ladder_cell.clone(), c178.clone());
                let first_history = [app(app(q.clone(), continuation.clone()), ladder_argument.clone())]
                    .into_iter().chain(ladder_history.clone()).collect::<Vec<_>>();
                let mut intermediate = cell_ladder_state.clone();
                for _ in 0..2 {
                    intermediate = lo_step(&intermediate).expect("cell ladder first readback");
                }
                assert_eq!(
                    decode_b06_call_input_any_tag(&intermediate),
                    Some((next_cell.clone(), c178.clone(), ladder_argument.clone(), first_history.clone())),
                    "cell ladder Bq exposure",
                );
                let exact_first = apply(
                    Expr::S,
                    [app(b(), q.clone()), next_cell.clone(), c178.clone(), ladder_argument.clone()]
                        .into_iter().chain(first_history.clone()),
                );
                assert_eq!(intermediate, exact_first, "cell ladder first readback raw term");

                let payload_at_tail = app(q.clone(), c178.clone());
                let continued_cell = app(next_cell.clone(), c178.clone());
                let mut recurrence = intermediate;
                for _ in 0..2 {
                    recurrence = lo_step(&recurrence).expect("cell ladder Bq recurrence");
                }
                assert_eq!(
                    decode_b06_call_input_any_tag(&recurrence),
                    Some((payload_at_tail.clone(), continued_cell.clone(), ladder_argument.clone(), first_history.clone())),
                    "cell ladder Bq recurrence",
                );
                let exact_recurrence = apply(
                    Expr::S,
                    [c178.clone(), payload_at_tail, continued_cell.clone(), ladder_argument.clone()]
                        .into_iter().chain(first_history.clone()),
                );
                assert_eq!(recurrence, exact_recurrence, "cell ladder recurrence raw term");

                let next_argument = app(argument130.clone(), continued_cell.clone());
                let next_history: Vec<Expr> = [
                    app(app(q.clone(), c178.clone()), continued_cell.clone()),
                    ladder_argument.clone(),
                ].into_iter().chain(first_history.clone()).collect();
                let mut returned = recurrence;
                for _ in 0..2 {
                    returned = lo_step(&returned).expect("cell ladder stored-cell return");
                }
                let decoded_return = decode_b06_call_input_any_tag(&returned).unwrap();
                println!("ladder_endpoint={endpoint}\\tfield_matches={}/{}/{}/{}\\tactual_history_len={}",
                    decoded_return.0 == q,
                    decoded_return.1 == continued_cell,
                    decoded_return.2 == next_argument,
                    decoded_return.3 == next_history,
                    decoded_return.3.len());
                assert_eq!(
                    Some(decoded_return),
                    Some((q.clone(), continued_cell.clone(), next_argument.clone(), next_history.clone())),
                    "cell ladder six-step return",
                );
                let exact_return = apply(
                    Expr::S,
                    [Expr::S, q.clone(), continued_cell.clone(), next_argument.clone()]
                        .into_iter().chain(next_history.clone()),
                );
                assert_eq!(returned, exact_return, "cell ladder return raw term");
                println!("archive_wrapped_payload_step{endpoint}\\tdecoded=true\\thistory_len={}", next_history.len());
                cell_ladder_state = returned;
                ladder_cell = next_cell;
                ladder_argument = next_argument;
                ladder_history = next_history;
            }
            if trace_step210_successor || trace_step364_tail {
                let labels = [
                    ("q", &q), ("c178", &c178), ("t", &argument130),
                    ("c94", &c94), ("b_term", &b_term), ("arg16", &arg16),
                    ("u", &u), ("seed", &seed),
                ];
                let mut successor = cell_ladder_state.clone();
                let mut state234: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state242: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state244: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state250: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state256: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state262: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state268: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state270: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state272: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state274: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state276: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state278: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state280: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state282: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state288: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state290: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state292: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state294: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state296: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state298: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state300: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state302: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                for offset in 1..=82 {
                    successor = lo_step(&successor)
                        .expect("step-210 successor remains reducible");
                    let spine_arity = spine_arguments(&successor).len();
                    let decoded_state = decode_b06_call_input_any_tag(&successor);
                    if offset == 24 {
                        state234 = decoded_state.clone();
                    }
                    if offset == 32 {
                        let (_, _, _, history234) = state234
                            .clone()
                            .expect("step-234 widened state");
                        let argument236 = app(
                            app(Expr::S, app(b(), q.clone())),
                            c178.clone(),
                        );
                        let argument238 = app(
                            app(q.clone(), c178.clone()),
                            argument236.clone(),
                        );
                        let continuation240 = app(
                            argument130.clone(),
                            argument236.clone(),
                        );
                        let argument240 = app(q.clone(), argument236);
                        let argument242 = app(c178.clone(), continuation240.clone());
                        let history242: Vec<Expr> = [
                            app(argument240, continuation240.clone()),
                            argument238,
                        ].into_iter().chain(history234).collect();
                        assert_eq!(
                            decoded_state,
                            Some((q.clone(), continuation240.clone(), argument242.clone(), history242.clone())),
                            "step-242 exact fields and history",
                        );
                        let exact_step242 = apply(
                            Expr::S,
                            [Expr::S, q.clone(), continuation240, argument242]
                                .into_iter()
                                .chain(history242),
                        );
                        assert_eq!(successor, exact_step242, "step-242 raw term");
                        println!("b06_step242_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            decode_b06_call_input_any_tag(&successor).unwrap().3.len());
                        state242 = decoded_state.clone();
                    }
                    if offset == 34 {
                        let (_, continuation242, argument242, history242) = state242
                            .clone()
                            .expect("step-242 decoded fields");
                        let argument236 = app(
                            app(Expr::S, app(b(), q.clone())),
                            c178.clone(),
                        );
                        let computed244 = app(
                            app(q.clone(), continuation242.clone()),
                            argument242.clone(),
                        );
                        let history244: Vec<Expr> = [computed244]
                            .into_iter()
                            .chain(history242)
                            .collect();
                        assert_eq!(
                            decoded_state,
                            Some((c94.clone(), argument236.clone(), argument242.clone(), history244.clone())),
                            "step-244 exact fields and history",
                        );
                        let exact_step244 = apply(
                            Expr::S,
                            [app(b(), q.clone()), c94.clone(), argument236, argument242]
                                .into_iter()
                                .chain(history244.clone()),
                        );
                        assert_eq!(successor, exact_step244, "step-244 raw term");
                        println!("b06_step244_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history244.len());
                        state244 = decoded_state.clone();
                    }
                    if offset == 40 {
                        let (_, argument236, argument242, history244) = state244
                            .clone()
                            .expect("step-244 decoded fields");
                        let continuation246 = app(c94.clone(), argument236.clone());
                        let argument248 = app(c178.clone(), continuation246.clone());
                        let history250: Vec<Expr> = [
                            app(app(q.clone(), continuation246.clone()), argument248.clone()),
                            app(app(q.clone(), argument236.clone()), continuation246),
                            argument242,
                        ].into_iter().chain(history244).collect();
                        assert_eq!(
                            decoded_state,
                            Some((b_term.clone(), argument236.clone(), argument248.clone(), history250.clone())),
                            "step-250 exact fields and history",
                        );
                        let exact_step250 = apply(
                            Expr::S,
                            [app(b(), q.clone()), b_term.clone(), argument236, argument248]
                                .into_iter()
                                .chain(history250.clone()),
                        );
                        assert_eq!(successor, exact_step250, "step-250 raw term");
                        println!("b06_step250_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history250.len());
                        state250 = decoded_state.clone();
                    }
                    if offset == 46 {
                        let (_, tail_cell, argument250, history250) = state250
                            .clone()
                            .expect("step-250 decoded fields");
                        let continuation252 = app(b_term.clone(), tail_cell.clone());
                        let argument256 = app(c178.clone(), continuation252.clone());
                        let history256: Vec<Expr> = [
                            app(app(q.clone(), continuation252.clone()), argument256.clone()),
                            app(app(q.clone(), tail_cell.clone()), continuation252),
                            argument250,
                        ].into_iter().chain(history250).collect();
                        assert_eq!(
                            decoded_state,
                            Some((arg16.clone(), tail_cell.clone(), argument256.clone(), history256.clone())),
                            "step-256 exact fields and history",
                        );
                        let exact_step256 = apply(
                            Expr::S,
                            [app(b(), q.clone()), arg16.clone(), tail_cell, argument256]
                                .into_iter()
                                .chain(history256.clone()),
                        );
                        assert_eq!(successor, exact_step256, "step-256 raw term");
                        println!("b06_step256_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history256.len());
                        state256 = decoded_state.clone();
                    }
                    if offset == 52 {
                        let (_, tail_cell, argument256, history256) = state256
                            .clone()
                            .expect("step-256 decoded fields");
                        let continuation260 = app(arg16.clone(), tail_cell.clone());
                        let argument262 = app(c178.clone(), continuation260.clone());
                        let history262: Vec<Expr> = [
                            app(app(q.clone(), continuation260.clone()), argument262.clone()),
                            app(app(q.clone(), tail_cell.clone()), continuation260),
                            argument256,
                        ].into_iter().chain(history256).collect();
                        assert_eq!(
                            decoded_state,
                            Some((u.clone(), tail_cell.clone(), argument262.clone(), history262.clone())),
                            "step-262 exact fields and history",
                        );
                        let exact_step262 = apply(
                            Expr::S,
                            [app(b(), q.clone()), u.clone(), tail_cell, argument262]
                                .into_iter()
                                .chain(history262.clone()),
                        );
                        assert_eq!(successor, exact_step262, "step-262 raw term");
                        println!("b06_step262_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history262.len());
                        state262 = decoded_state.clone();
                    }
                    if offset == 58 {
                        let (_, tail_cell, argument262, history262) = state262
                            .clone()
                            .expect("step-262 decoded fields");
                        let continuation266 = app(u.clone(), tail_cell.clone());
                        let argument268 = app(c178.clone(), continuation266.clone());
                        let history268: Vec<Expr> = [
                            app(app(q.clone(), continuation266.clone()), argument268.clone()),
                            app(app(q.clone(), tail_cell.clone()), continuation266),
                            argument262,
                        ].into_iter().chain(history262).collect();
                        assert_eq!(
                            decoded_state,
                            Some((seed.clone(), tail_cell.clone(), argument268.clone(), history268.clone())),
                            "step-268 exact fields and history",
                        );
                        let exact_step268 = apply(
                            Expr::S,
                            [app(b(), q.clone()), seed.clone(), tail_cell, argument268]
                                .into_iter()
                                .chain(history268.clone()),
                        );
                        assert_eq!(successor, exact_step268, "step-268 raw term");
                        println!("b06_step268_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history268.len());
                        state268 = decoded_state.clone();
                    }
                    if offset == 60 {
                        let (_, tail_cell, argument268, history268) = state268
                            .clone()
                            .expect("step-268 decoded fields");
                        let continuation270 = app(seed.clone(), tail_cell.clone());
                        let payload270 = app(q.clone(), tail_cell.clone());
                        assert_eq!(
                            decoded_state,
                            Some((payload270.clone(), continuation270.clone(), argument268.clone(), history268.clone())),
                            "step-270 exact fields and history",
                        );
                        let exact_step270 = apply(
                            Expr::S,
                            [tail_cell, payload270, continuation270, argument268]
                                .into_iter()
                                .chain(history268.clone()),
                        );
                        assert_eq!(successor, exact_step270, "step-270 raw term");
                        println!("b06_step270_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history268.len());
                        state270 = decoded_state.clone();
                    }
                    if offset == 62 {
                        let (payload270, continuation270, argument268, history268) = state270
                            .clone()
                            .expect("step-270 decoded fields");
                        let argument272 = app(c178.clone(), continuation270.clone());
                        let history272: Vec<Expr> = [
                            app(payload270, continuation270.clone()),
                            argument268,
                        ].into_iter().chain(history268).collect();
                        assert_eq!(
                            decoded_state,
                            Some((q.clone(), continuation270.clone(), argument272.clone(), history272.clone())),
                            "step-272 exact fields and history",
                        );
                        let exact_step272 = apply(
                            Expr::S,
                            [Expr::S, q.clone(), continuation270, argument272]
                                .into_iter()
                                .chain(history272.clone()),
                        );
                        assert_eq!(successor, exact_step272, "step-272 raw term");
                        println!("b06_step272_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history272.len());
                        state272 = decoded_state.clone();
                    }
                    if offset == 64 {
                        let (_, continuation272, argument272, history272) = state272
                            .clone()
                            .expect("step-272 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone()
                            .expect("step-268 decoded fields");
                        let computed274 = app(app(q.clone(), continuation272.clone()), argument272.clone());
                        let history274: Vec<Expr> = [argument272, computed274]
                            .into_iter()
                            .chain(history272)
                            .collect();
                        assert_eq!(
                            decoded_state,
                            Some((tower(0), q.clone(), tail_cell.clone(), history274.clone())),
                            "step-274 exact fields and history",
                        );
                        let exact_step274 = apply(
                            Expr::S,
                            [Expr::S, tower(0), q.clone(), tail_cell]
                                .into_iter()
                                .chain(history274.clone()),
                        );
                        assert_eq!(successor, exact_step274, "step-274 raw term");
                        println!("b06_step274_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history274.len());
                        state274 = decoded_state.clone();
                    }
                    if offset == 66 {
                        let (_, _, tail_cell, history274) = state274
                            .clone()
                            .expect("step-274 decoded fields");
                        let payload276 = app(b(), Expr::S);
                        let argument276 = app(app(tower(0), q.clone()), tail_cell.clone());
                        assert_eq!(
                            decoded_state,
                            Some((payload276.clone(), tail_cell.clone(), argument276.clone(), history274.clone())),
                            "step-276 exact fields and history",
                        );
                        let exact_step276 = apply(
                            Expr::S,
                            [Expr::S, payload276, tail_cell, argument276]
                                .into_iter()
                                .chain(history274.clone()),
                        );
                        assert_eq!(successor, exact_step276, "step-276 raw term");
                        println!("b06_step276_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history274.len());
                        state276 = decoded_state.clone();
                    }
                    if offset == 68 {
                        let (_, tail_cell, argument276, history276) = state276
                            .clone()
                            .expect("step-276 decoded fields");
                        let argument278 = app(
                            app(app(b(), Expr::S), tail_cell.clone()),
                            argument276.clone(),
                        );
                        assert_eq!(
                            decoded_state,
                            Some((c178.clone(), argument276.clone(), argument278.clone(), history276.clone())),
                            "step-278 exact fields and history",
                        );
                        let exact_step278 = apply(
                            Expr::S,
                            [app(b(), q.clone()), c178.clone(), argument276, argument278]
                                .into_iter()
                                .chain(history276.clone()),
                        );
                        assert_eq!(successor, exact_step278, "step-278 raw term");
                        println!("b06_step278_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history276.len());
                        state278 = decoded_state.clone();
                    }
                    if offset == 70 {
                        let (payload278, continuation278, argument278, history278) = state278
                            .clone()
                            .expect("step-278 decoded fields");
                        let payload280 = app(q.clone(), continuation278.clone());
                        let continuation280 = app(payload278.clone(), continuation278.clone());
                        assert_eq!(
                            decoded_state,
                            Some((payload280.clone(), continuation280.clone(), argument278.clone(), history278.clone())),
                            "step-280 exact fields and history",
                        );
                        let exact_step280 = apply(
                            Expr::S,
                            [continuation278, payload280, continuation280, argument278]
                                .into_iter()
                                .chain(history278.clone()),
                        );
                        assert_eq!(successor, exact_step280, "step-280 raw term");
                        println!("b06_step280_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history278.len());
                        state280 = decoded_state.clone();
                    }
                    if offset == 72 {
                        let (payload280, continuation280, argument280, history280) = state280
                            .clone()
                            .expect("step-280 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone()
                            .expect("step-268 decoded fields");
                        let bq = app(b(), q.clone());
                        let history282: Vec<Expr> = [
                            continuation280.clone(),
                            app(payload280, continuation280),
                            argument280,
                        ].into_iter().chain(history280).collect();
                        assert_eq!(
                            decoded_state,
                            Some((q.clone(), bq.clone(), tail_cell.clone(), history282.clone())),
                            "step-282 exact fields and history",
                        );
                        let exact_step282 = apply(
                            Expr::S,
                            [Expr::S, q.clone(), bq, tail_cell]
                                .into_iter()
                                .chain(history282.clone()),
                        );
                        assert_eq!(successor, exact_step282, "step-282 raw term");
                        println!("b06_step282_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history282.len());
                        state282 = decoded_state.clone();
                    }
                    if offset == 78 {
                        let (_, _, tail_cell, history282) = state282
                            .clone()
                            .expect("step-282 decoded fields");
                        let argument286 = app(
                            app(q.clone(), app(b(), q.clone())),
                            tail_cell.clone(),
                        );
                        let payload288 = app(q.clone(), argument286.clone());
                        let continuation288 = app(c178.clone(), argument286.clone());
                        let argument288 = app(app(q.clone(), tail_cell.clone()), argument286.clone());
                        assert_eq!(
                            decoded_state,
                            Some((payload288.clone(), continuation288.clone(), argument288.clone(), history282.clone())),
                            "step-288 exact fields and history",
                        );
                        let exact_step288 = apply(
                            Expr::S,
                            [argument286, payload288, continuation288, argument288]
                                .into_iter()
                                .chain(history282.clone()),
                        );
                        assert_eq!(successor, exact_step288, "step-288 raw term");
                        println!("b06_step288_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history282.len());
                        state288 = decoded_state.clone();
                    }
                    if offset == 80 {
                        let (payload288, continuation288, argument288, history288) = state288
                            .clone()
                            .expect("step-288 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone()
                            .expect("step-268 decoded fields");
                        let bq = app(b(), q.clone());
                        let payload290 = app(app(b(), Expr::S), bq.clone());
                        let history290: Vec<Expr> = [
                            app(payload288, continuation288.clone()),
                            argument288,
                        ].into_iter().chain(history288).collect();
                        assert_eq!(
                            decoded_state,
                            Some((payload290.clone(), tail_cell.clone(), continuation288.clone(), history290.clone())),
                            "step-290 exact fields and history",
                        );
                        let exact_step290 = apply(
                            Expr::S,
                            [bq, payload290, tail_cell, continuation288]
                                .into_iter()
                                .chain(history290.clone()),
                        );
                        assert_eq!(successor, exact_step290, "step-290 raw term");
                        println!("b06_step290_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history290.len());
                        state290 = decoded_state.clone();
                    }
                    if offset == 82 {
                        let (payload290, _, argument290, history290) = state290
                            .clone()
                            .expect("step-290 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone()
                            .expect("step-268 decoded fields");
                        let payload292 = app(q.clone(), tail_cell.clone());
                        let continuation292 = app(payload290, tail_cell.clone());
                        assert_eq!(
                            decoded_state,
                            Some((payload292.clone(), continuation292.clone(), argument290.clone(), history290.clone())),
                            "step-292 exact fields and history",
                        );
                        let exact_step292 = apply(
                            Expr::S,
                            [tail_cell, payload292, continuation292, argument290]
                                .into_iter()
                                .chain(history290.clone()),
                        );
                        assert_eq!(successor, exact_step292, "step-292 raw term");
                        println!("b06_step292_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history290.len());
                        state292 = decoded_state.clone();
                    }
                    let decoded = decoded_state
                        .map(|(tag, continuation, argument, history)| format!(
                            "tag={};continuation={};argument={};history={}",
                            pretty_labeled(&tag, &labels, 5),
                            pretty_labeled(&continuation, &labels, 5),
                            pretty_labeled(&argument, &labels, 5),
                            history.len(),
                        ))
                        .unwrap_or_else(|| "not-a-widened-B06-call".to_string());
                    println!(
                        "b06_step210_successor\tstep={}\tspine_arity={}\t{}\tshape={}",
                        210 + offset,
                        spine_arity,
                        decoded,
                        pretty_labeled(&successor, &labels, 6),
                    );
                }
                let mut followup = successor.clone();
                let mut raw_step304: Option<Expr> = None;
                let mut state306: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state308: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state310: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state312: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state314: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state340: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                let mut state348: Option<(Expr, Expr, Expr, Vec<Expr>)> = None;
                for step in 293..=364 {
                    followup = lo_step(&followup)
                        .expect("step-292 continuation remains reducible");
                    let decoded_state = decode_b06_call_input_any_tag(&followup);
                    if step == 294 {
                        let (payload292, continuation292, argument292, history292) = state292
                            .clone()
                            .expect("step-292 decoded fields");
                        let payload294 = q.clone();
                        let argument294 = app(c178.clone(), continuation292.clone());
                        let history294: Vec<Expr> = [
                            app(payload292, continuation292.clone()),
                            argument292,
                        ].into_iter().chain(history292).collect();
                        assert_eq!(
                            decoded_state,
                            Some((payload294.clone(), continuation292.clone(), argument294.clone(), history294.clone())),
                            "step-294 exact fields and history",
                        );
                        let exact_step294 = apply(
                            Expr::S,
                            [Expr::S, payload294, continuation292, argument294]
                                .into_iter()
                                .chain(history294.clone()),
                        );
                        assert_eq!(followup, exact_step294, "step-294 raw term");
                        println!("b06_step294_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history294.len());
                        state294 = decoded_state.clone();
                    }
                    if step == 296 {
                        let (_, continuation294, _, history294) = state294
                            .clone()
                            .expect("step-294 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone()
                            .expect("step-268 decoded fields");
                        let argument296 = tail_cell.clone();
                        let stored_cell = c178.clone();
                        let history296: Vec<Expr> = [
                            app(stored_cell.clone(), continuation294.clone()),
                            app(
                                app(q.clone(), continuation294.clone()),
                                app(stored_cell, continuation294),
                            ),
                        ].into_iter().chain(history294).collect();
                        assert_eq!(
                            decoded_state,
                            Some((Expr::S, app(b(), q.clone()), argument296.clone(), history296.clone())),
                            "step-296 exact fields and history",
                        );
                        let exact_step296 = apply(
                            Expr::S,
                            [Expr::S, Expr::S, app(b(), q.clone()), argument296]
                                .into_iter()
                                .chain(history296.clone()),
                        );
                        assert_eq!(followup, exact_step296, "step-296 raw term");
                        println!("b06_step296_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history296.len());
                        state296 = decoded_state.clone();
                    }
                    if step == 298 {
                        let (_, _, _, history296) = state296
                            .clone()
                            .expect("step-296 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone()
                            .expect("step-268 decoded fields");
                        let argument298 = app(
                            app(Expr::S, app(b(), q.clone())),
                            tail_cell.clone(),
                        );
                        assert_eq!(
                            decoded_state,
                            Some((q.clone(), tail_cell.clone(), argument298.clone(), history296.clone())),
                            "step-298 exact fields and history",
                        );
                        let exact_step298 = apply(
                            Expr::S,
                            [Expr::S, q.clone(), tail_cell, argument298]
                                .into_iter()
                                .chain(history296.clone()),
                        );
                        assert_eq!(followup, exact_step298, "step-298 raw term");
                        println!("b06_step298_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history296.len());
                        state298 = decoded_state.clone();
                    }
                    if step == 300 {
                        let (_, continuation298, argument298, history298) = state298
                            .clone()
                            .expect("step-298 decoded fields");
                        let argument300 = app(
                            app(q.clone(), continuation298.clone()),
                            argument298.clone(),
                        );
                        assert_eq!(
                            decoded_state,
                            Some((c178.clone(), argument298.clone(), argument300.clone(), history298.clone())),
                            "step-300 exact fields and history",
                        );
                        let exact_step300 = apply(
                            Expr::S,
                            [app(b(), q.clone()), c178.clone(), argument298, argument300]
                                .into_iter()
                                .chain(history298.clone()),
                        );
                        assert_eq!(followup, exact_step300, "step-300 raw term");
                        println!("b06_step300_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history298.len());
                        state300 = decoded_state.clone();
                    }
                    if step == 302 {
                        let (_, continuation300, argument300, history300) = state300
                            .clone()
                            .expect("step-300 decoded fields");
                        let payload302 = app(q.clone(), continuation300.clone());
                        let continuation302 = app(c178.clone(), continuation300.clone());
                        assert_eq!(
                            decoded_state,
                            Some((payload302.clone(), continuation302.clone(), argument300.clone(), history300.clone())),
                            "step-302 exact fields and history",
                        );
                        let exact_step302 = apply(
                            Expr::S,
                            [continuation300, payload302, continuation302, argument300]
                                .into_iter()
                                .chain(history300.clone()),
                        );
                        assert_eq!(followup, exact_step302, "step-302 raw term");
                        println!("b06_step302_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history300.len());
                        state302 = decoded_state.clone();
                    }
                    if step == 304 {
                        let (payload302, continuation302, argument302, history302) = state302
                            .clone()
                            .expect("step-302 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone()
                            .expect("step-268 decoded fields");
                        let argument304 = app(tail_cell.clone(), continuation302.clone());
                        let history304: Vec<Expr> = [
                            app(payload302, continuation302.clone()),
                            argument302,
                        ].into_iter().chain(history302).collect();
                        assert_eq!(
                            decoded_state,
                            Some((q.clone(), continuation302.clone(), argument304.clone(), history304.clone())),
                            "step-304 exact fields and history",
                        );
                        let exact_step304 = apply(
                            Expr::S,
                            [Expr::S, q.clone(), continuation302, argument304]
                                .into_iter()
                                .chain(history304.clone()),
                        );
                        assert_eq!(followup, exact_step304, "step-304 raw term");
                        println!("b06_step304_exact\tdecoded=true\traw_term=true\thistory_len={}",
                            history304.len());
                        raw_step304 = Some(followup.clone());
                    }
                    if step == 306 {
                        let (_, c304, a304, h304) = decode_b06_call_input_any_tag(
                            raw_step304.as_ref().expect("step-304 raw state"),
                        ).expect("step-304 decoded state");
                        let continuation_spine = spine_arguments(&c304);
                        assert!(continuation_spine.len() >= 3, "step-304 continuation spine");
                        let q_c304 = app(q.clone(), c304.clone());
                        let computed = app(q_c304, a304.clone());
                        let expected_history = std::iter::once(computed.clone())
                            .chain(h304.clone()).collect::<Vec<_>>();
                        let expected_306 = Some((
                            continuation_spine[1].clone(),
                            continuation_spine[2].clone(),
                            a304,
                            expected_history.clone(),
                        ));
                        let exact_two_step = apply(
                            app(app(c304, expected_306.as_ref().unwrap().2.clone()), computed),
                            h304,
                        );
                        assert_eq!(followup, exact_two_step, "step-306 generic two-step raw term");
                        assert_eq!(decoded_state, expected_306, "step-306 stored-spine fields/history");
                        println!("b06_step306_stored_spine_formula\tdecoded=true\traw_term=true\thistory_len={}",
                            expected_history.len());
                        state306 = decoded_state.clone();
                    }
                    if step == 308 {
                        let (cell, tail, argument306, history306) = state306
                            .clone().expect("step-306 decoded fields");
                        let payload308 = app(q.clone(), tail.clone());
                        let continuation308 = app(cell, tail.clone());
                        let expected_history = history306.clone();
                        let expected_308 = Some((
                            payload308.clone(), continuation308.clone(),
                            argument306.clone(), expected_history.clone(),
                        ));
                        let exact_step308 = apply(
                            Expr::S,
                            [tail, payload308, continuation308, argument306]
                                .into_iter().chain(expected_history.clone()),
                        );
                        assert_eq!(followup, exact_step308, "step-308 Bq-tag raw term");
                        assert_eq!(decoded_state, expected_308, "step-308 Bq-tag fields/history");
                        println!("b06_step308_bq_tag_formula\tdecoded=true\traw_term=true\thistory_len={}",
                            expected_history.len());
                        state308 = decoded_state.clone();
                    }
                    if step == 310 {
                        let (payload308, continuation308, argument308, history308) = state308
                            .clone().expect("step-308 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone().expect("step-268 decoded fields");
                        let argument310 = app(tail_cell, continuation308.clone());
                        let history310: Vec<Expr> = [
                            app(payload308, continuation308.clone()), argument308,
                        ].into_iter().chain(history308).collect();
                        let expected_310 = Some((
                            q.clone(), continuation308.clone(), argument310.clone(), history310.clone(),
                        ));
                        let exact_step310 = apply(
                            Expr::S,
                            [Expr::S, q.clone(), continuation308, argument310]
                                .into_iter().chain(history310.clone()),
                        );
                        assert_eq!(followup, exact_step310, "step-310 S(Bq)-tag raw term");
                        assert_eq!(decoded_state, expected_310, "step-310 S(Bq)-tag fields/history");
                        println!("b06_step310_s_bq_tag_formula\tdecoded=true\traw_term=true\thistory_len={}",
                            history310.len());
                        let (_, continuation310, _, _) = decoded_state
                            .clone().expect("step-310 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone().expect("step-268 decoded fields");
                        let tail = app(app(Expr::S, app(b(), q.clone())), tail_cell);
                        let mut nested_seed = seed.clone();
                        for _ in 0..5 {
                            nested_seed = app(app(Expr::S, app(b(), q.clone())), nested_seed);
                        }
                        assert_eq!(continuation310, app(nested_seed, tail),
                            "step-310 continuation is a depth-five cell nest over the seed");
                        state310 = decoded_state.clone();
                    }
                    if step == 312 {
                        let (_, continuation310, argument310, history310) = state310
                            .clone().expect("step-310 decoded fields");
                        let continuation_spine = spine_arguments(&continuation310);
                        assert!(continuation_spine.len() >= 3, "step-310 continuation spine");
                        let computed = app(
                            app(q.clone(), continuation310.clone()), argument310.clone(),
                        );
                        let history312 = std::iter::once(computed.clone())
                            .chain(history310.clone()).collect::<Vec<_>>();
                        let expected_312 = Some((
                            continuation_spine[1].clone(),
                            continuation_spine[2].clone(),
                            argument310.clone(),
                            history312.clone(),
                        ));
                        let exact_step312 = apply(
                            app(app(continuation310, argument310), computed),
                            history310,
                        );
                        assert_eq!(followup, exact_step312, "step-312 stored-spine raw term");
                        assert_eq!(decoded_state, expected_312, "step-312 stored-spine fields/history");
                        println!("b06_step312_stored_spine_formula\tdecoded=true\traw_term=true\thistory_len={}",
                            history312.len());
                        state312 = decoded_state.clone();
                    }
                    if step == 314 {
                        let (cell, tail, argument312, history312) = state312
                            .clone().expect("step-312 decoded fields");
                        let payload314 = app(q.clone(), tail.clone());
                        let continuation314 = app(cell, tail.clone());
                        let expected_314 = Some((
                            payload314.clone(), continuation314.clone(),
                            argument312.clone(), history312.clone(),
                        ));
                        let exact_step314 = apply(
                            Expr::S,
                            [tail, payload314, continuation314, argument312]
                                .into_iter().chain(history312.clone()),
                        );
                        assert_eq!(followup, exact_step314, "step-314 Bq-tag raw term");
                        assert_eq!(decoded_state, expected_314, "step-314 Bq-tag fields/history");
                        println!("b06_step314_bq_tag_formula\tdecoded=true\traw_term=true\thistory_len={}",
                            history312.len());
                        state314 = decoded_state.clone();
                    }
                    if step == 316 {
                        let (_, tail, _, _) = state312
                            .clone().expect("step-312 decoded fields");
                        let tail_spine = spine_arguments(&tail);
                        assert!(tail_spine.len() >= 2, "step-312 stored S(Bq) tail");
                        let tail_cell = tail_spine[1].clone();
                        let (payload314, continuation314, argument314, history314) = state314
                            .clone().expect("step-314 decoded fields");
                        let argument316 = app(tail_cell, continuation314.clone());
                        let history316: Vec<Expr> = [
                            app(payload314, continuation314.clone()), argument314,
                        ].into_iter().chain(history314).collect();
                        let expected_316 = Some((
                            q.clone(), continuation314.clone(), argument316.clone(), history316.clone(),
                        ));
                        let exact_step316 = apply(
                            Expr::S,
                            [Expr::S, q.clone(), continuation314, argument316]
                                .into_iter().chain(history316.clone()),
                        );
                        assert_eq!(followup, exact_step316, "step-316 S(Bq)-tag raw term");
                        assert_eq!(decoded_state, expected_316, "step-316 S(Bq)-tag fields/history");
                        println!("b06_step316_s_bq_tag_formula\tdecoded=true\traw_term=true\thistory_len={}",
                            history316.len());
                    }
                    if step == 340 {
                        let (_, _, argument310, history310) = state310
                            .clone().expect("step-310 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone().expect("step-268 decoded fields");
                        let tail = app(app(Expr::S, app(b(), q.clone())), tail_cell.clone());
                        let mut run_argument = argument310;
                        let mut run_history = history310;
                        for depth in (1..=5).rev() {
                            let mut current_cell = seed.clone();
                            for _ in 0..depth {
                                current_cell = app(app(Expr::S, app(b(), q.clone())), current_cell);
                            }
                            let mut next_cell = seed.clone();
                            for _ in 0..(depth - 1) {
                                next_cell = app(app(Expr::S, app(b(), q.clone())), next_cell);
                            }
                            let current_continuation = app(current_cell, tail.clone());
                            let next_continuation = app(next_cell, tail.clone());
                            let next_argument = app(tail_cell.clone(), next_continuation.clone());
                            run_history = [
                                app(app(q.clone(), tail.clone()), next_continuation),
                                run_argument.clone(),
                                app(app(q.clone(), current_continuation), run_argument.clone()),
                            ].into_iter().chain(run_history).collect();
                            run_argument = next_argument;
                        }
                        let expected_340 = Some((
                            q.clone(), app(seed.clone(), tail.clone()),
                            run_argument.clone(), run_history.clone(),
                        ));
                        let exact_step340 = apply(
                            Expr::S,
                            [Expr::S, q.clone(), app(seed.clone(), tail), run_argument]
                                .into_iter().chain(run_history.clone()),
                        );
                        assert_eq!(followup, exact_step340, "step-340 finite ladder exact term");
                        assert_eq!(decoded_state, expected_340, "step-340 finite ladder fields/history");
                        println!("b06_step340_depth5_ladder\tdecoded=true\traw_term=true\thistory_len={}",
                            run_history.len());
                        state340 = decoded_state.clone();
                    }
                    if step == 348 {
                        let (payload340, continuation340, argument340, history340) = state340
                            .clone().expect("step-340 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone().expect("step-268 decoded fields");
                        assert_eq!(payload340, q, "step-340 payload before seed dispatch");
                        let inner = app(app(Expr::S, app(b(), q.clone())), tail_cell.clone());
                        let computed = app(app(tower(0), q.clone()), inner.clone());
                        let first_history: Vec<Expr> = [
                            argument340.clone(),
                            app(app(q.clone(), continuation340.clone()), argument340.clone()),
                        ].into_iter().chain(history340.clone()).collect();
                        let next_argument = apply(app(b(), Expr::S), [inner, computed.clone()]);
                        let expected_348 = Some((
                            app(q.clone(), computed.clone()),
                            app(tail_cell.clone(), computed.clone()),
                            next_argument.clone(), first_history.clone(),
                        ));
                        let exact_step348 = apply(
                            Expr::S,
                            [computed.clone(), app(q.clone(), computed.clone()),
                                app(tail_cell, computed), next_argument]
                                .into_iter().chain(first_history.clone()),
                        );
                        assert_eq!(decoded_state, expected_348, "step-348 seed-return fields/history");
                        assert_eq!(followup, exact_step348, "step-348 seed-return raw term");
                        println!("b06_step348_seed_return\tdecoded=true\traw_term=true\thistory_len={}",
                            first_history.len());
                        state348 = decoded_state.clone();
                    }
                    if step == 364 {
                        let (payload348, continuation348, argument218, history218) = state348
                            .clone().expect("step-348 decoded fields");
                        let (_, tail_cell, _, _) = state268
                            .clone().expect("step-268 decoded fields");
                        let inner = app(app(Expr::S, app(b(), q.clone())), tail_cell.clone());
                        let computed = app(app(tower(0), q.clone()), inner.clone());
                        let expected_payload218 = app(q.clone(), computed.clone());
                        let expected_continuation218 = app(tail_cell.clone(), computed.clone());
                        assert_eq!(payload348, expected_payload218, "step-348 payload");
                        assert_eq!(continuation348, expected_continuation218, "step-348 continuation");
                        let history220: Vec<Expr> = [
                            continuation348.clone(),
                            app(payload348.clone(), continuation348.clone()),
                            argument218.clone(),
                        ].into_iter().chain(history218.clone()).collect();
                        let argument222 = app(app(q.clone(), app(b(), q.clone())), inner.clone());
                        let argument224 = app(app(q.clone(), inner.clone()), argument222.clone());
                        let p = app(app(b(), Expr::S), app(b(), q.clone()));
                        let argument228 = app(tail_cell.clone(), argument222.clone());
                        let history228: Vec<Expr> = [
                            app(app(q.clone(), argument222), argument228.clone()), argument224,
                        ].into_iter().chain(history220).collect();
                        let history232: Vec<Expr> = [
                            app(app(q.clone(), inner.clone()), app(p.clone(), inner.clone())),
                            argument228,
                        ].into_iter().chain(history228).collect();
                        let p_inner = app(p, inner.clone());
                        let argument234 = app(tail_cell, p_inner.clone());
                        let history234: Vec<Expr> = [
                            argument234.clone(),
                            app(app(q.clone(), p_inner), argument234.clone()),
                        ].into_iter().chain(history232).collect();
                        let expected_364 = Some((
                            Expr::S, app(b(), q.clone()), inner.clone(), history234.clone(),
                        ));
                        let exact_step364 = apply(
                            Expr::S,
                            [Expr::S, Expr::S, app(b(), q.clone()), inner]
                                .into_iter().chain(history234.clone()),
                        );
                        assert_eq!(decoded_state, expected_364, "step-364 24-step return fields/history");
                        assert_eq!(followup, exact_step364, "step-364 24-step return raw term");
                        println!("b06_step364_route_endpoint\tdecoded=true\traw_term=true\thistory_len={}",
                            history234.len());
                    }
                    let decoded = decoded_state
                        .map(|(payload, continuation, argument, history)| format!(
                            "payload={};continuation={};argument={};history={}",
                            pretty_labeled(&payload, &labels, 5),
                            pretty_labeled(&continuation, &labels, 5),
                            pretty_labeled(&argument, &labels, 5),
                            history.len(),
                        ))
                        .unwrap_or_else(|| "not-a-widened-B06-call".to_string());
                    println!(
                        "b06_step292_followup\tstep={step}\tspine_arity={}\t{decoded}\tshape={}",
                        spine_arguments(&followup).len(),
                        pretty_labeled(&followup, &labels, 6),
                    );
                }
                if trace_step364_tail {
                    let mut tail_state = followup.clone();
                    for step in 365..=452 {
                        tail_state = lo_step(&tail_state)
                            .expect("step-364 continuation remains reducible");
                        if step % 2 != 0 {
                            continue;
                        }
                        let args = spine_arguments(&tail_state);
                        let state = decode_b06_call_input_any_tag(&tail_state)
                            .map(|(tag, continuation, argument, history)| format!(
                                "tag={};continuation={};argument={};history={}",
                                pretty_labeled(&tag, &labels, 4),
                                pretty_labeled(&continuation, &labels, 4),
                                pretty_labeled(&argument, &labels, 4),
                                history.len(),
                            ))
                            .unwrap_or_else(|| "not-a-widened-B06-call".to_string());
                        let prefix = args.iter().take(5)
                            .map(|arg| pretty_labeled(arg, &labels, 3))
                            .collect::<Vec<_>>().join("|");
                        println!(
                            "b06_step364_tail\tstep={step}\tspine_arity={}\t{state}\tprefix={prefix}",
                            args.len(),
                        );
                    }
                }
            }
            println!("archive_wrapped_payload_step106\tdecoded={}\tfields={:?}", step106.is_some(), step106.as_ref().map(|(payload, continuation, argument, history)| (
                pretty_labeled(payload, &[("q", &q), ("seed", &seed), ("c", &c94)], 8),
                pretty_labeled(continuation, &[("q", &q), ("seed", &seed), ("c", &c94)], 8),
                pretty_labeled(argument, &[("q", &q), ("seed", &seed), ("c", &c94)], 8),
                history.len(),
            )));
            let fifty_eight_summary = fifty_eight_decoded.as_ref().map(
                |(payload, continuation, argument, history)| (
                    pretty_labeled(payload, &[("q", &q), ("seed", &seed), ("a", &arg16)], 8),
                    pretty_labeled(continuation, &[("q", &q), ("seed", &seed), ("a", &arg16)], 8),
                    pretty_labeled(argument, &[("q", &q), ("seed", &seed), ("a", &arg16)], 8),
                    history.len(),
                ),
            );
            println!("archive_wrapped_payload_s_seed_step58\tdecoded={}\tfields={fifty_eight_summary:?}", fifty_eight_decoded.is_some());
            s_seed_twenty_two_step = true;
            s_seed_thirty_two_step = true;
            s_seed_forty_six_step = true;
            s_seed_fifty_four_step = true;
            s_seed_fifty_six_step = true;
            s_seed_fifty_eight_step = fifty_eight_decoded.is_some();
        }
        let eighth_summary = eighth_decoded.as_ref().map(
            |(payload, continuation, argument, history)| {
                (
                    pretty_labeled(&payload, &[("q", &q), ("seed", &seed)], 8),
                    pretty_labeled(&continuation, &[("q", &q), ("seed", &seed)], 8),
                    pretty_labeled(&argument, &[("q", &q), ("seed", &seed)], 8),
                    history.len(),
                )
            },
        );
        println!(
            "archive_wrapped_payload_fifth_fields\tseed={label}\tpayload_leaves={}\tcontinuation_leaves={}\targument_leaves={}\thistory_len={}\thistory_head_leaves={:?}\tsixth_decode={}\tsixth_fields={sixth_summary:?}\tseventh_decode=true\tseventh_history_len={}\teighth_head={eighth_head}\teighth_arity={}\teighth_fields={eighth_summary:?}\ts_seed_twenty_two_step={s_seed_twenty_two_step}\ts_seed_thirty_two_step={s_seed_thirty_two_step}\ts_seed_forty_six_step={s_seed_forty_six_step}\ts_seed_fifty_four_step={s_seed_fifty_four_step}\ts_seed_fifty_six_step={s_seed_fifty_six_step}\ts_seed_fifty_eight_step={s_seed_fifty_eight_step}\ts_seed_sixty_step={s_seed_sixty_step}\ts_seed_sixty_two_step={s_seed_sixty_two_step}\ts_seed_seventy_step={s_seed_seventy_step}\ts_seed_seventy_two_step={s_seed_seventy_two_step}\ts_seed_seventy_four_step={s_seed_seventy_four_step}\ts_seed_seventy_six_step={s_seed_seventy_six_step}",
            leaves(&fifth_payload),
            leaves(&fifth_continuation),
            leaves(&fifth_argument),
            fifth_history.len(),
            fifth_history.first().map(|term| leaves(term)),
            sixth_parse.is_some(),
            seventh_history_len,
            eighth_spine.len(),
        );

        let mut current = initial.clone();
        let mut transitions = 0usize;
        let mut max_leaves = leaves(&current);
        let mut failed_at = None;
        let mut snapshots = Vec::new();
        for transition in 0..24 {
            let Some((state_payload, continuation, argument, history)) =
                decode_b06_call_input(&current)
            else {
                failed_at = Some(transition);
                break;
            };
            if transition < 12 {
                snapshots.push(format!(
                    "{}:{}/{}/{}:h{}",
                    transition,
                    leaves(&state_payload),
                    leaves(&continuation),
                    leaves(&argument),
                    history.len()
                ));
            }
            let Some(first) = lo_step(&current) else {
                failed_at = Some(transition);
                break;
            };
            let Some(next) = lo_step(&first) else {
                failed_at = Some(transition);
                break;
            };
            current = next;
            transitions += 1;
            if let Some(expected) = formal_states.get(transitions - 1) {
                assert_eq!(
                    &current, expected,
                    "the first three re-entry states must match the Lean formulas for x={label}"
                );
            }
            max_leaves = max_leaves.max(leaves(&current));
            if leaves(&current) > 500_000 {
                failed_at = Some(transition + 1);
                break;
            }
        }
        let retained_marker = occurrences(&current, 77);
        let mut failure_head = &current;
        while let Expr::App(left, _) = failure_head {
            failure_head = left;
        }
        let failure_args = spine_arguments(&current);
        let failure_signature = format!(
            "head={:?},arity={},prefix={:?}",
            failure_head,
            failure_args.len(),
            failure_args
                .iter()
                .take(4)
                .map(|arg| match arg {
                    Expr::S => "S",
                    Expr::Var(_) => "Var",
                    Expr::App(_, _) => "App",
                })
                .collect::<Vec<_>>()
        );
        if label == "B" && failed_at == Some(8) {
            assert_eq!(failure_head, &Expr::S);
            assert_eq!(failure_args.len(), 16);
            assert!(matches!(failure_args.first(), Some(Expr::App(_, _))));
        }
        println!(
            "archive_wrapped_payload_reentry\tinitial_payload={label}\tdecoded_transitions={transitions}\tfirst_decode_failure={failed_at:?}\tfailure_signature={failure_signature}\tmax_leaves={max_leaves}\tmarker_occurrences={retained_marker}\tstates={}",
            snapshots.join(",")
        );
        if reentry_through_fifth_only {
            continue;
        }

        let mut widened = initial;
        let mut widened_transitions = 0usize;
        let mut widened_max_leaves = leaves(&widened);
        let mut widened_failure = None;
        let mut tag_s = 0usize;
        let mut tag_app = 0usize;
        let mut tag_var = 0usize;
        let mut tag_spine_head_s = 0usize;
        let mut tag_spine_head_var = 0usize;
        let mut tag_spine_arity_buckets = [0usize; 4];
        let mut continuation_condition = 0usize;
        let mut first_all_left = 0usize;
        let mut second_all_left = 0usize;
        let mut max_first_depth = 0usize;
        let mut max_second_depth = 0usize;
        let mut first_address_example = String::new();
        let mut second_address_example = String::new();
        let mut tag_transition_counts = [[0usize; 3]; 3];
        let mut first_at_expected_prefix = 0usize;
        let mut second_at_s_head_expected_prefix = 0usize;
        let mut second_at_tag_prefix = 0usize;
        let mut second_below_tag_prefix = 0usize;
        let mut signature_state_counts = BTreeMap::<String, usize>::new();
        let mut signature_transition_counts = BTreeMap::<String, usize>::new();
        let mut refined_state_counts = BTreeMap::<String, usize>::new();
        let mut refined_transition_counts = BTreeMap::<String, usize>::new();
        let mut payload_state_counts = BTreeMap::<String, usize>::new();
        let mut payload_transition_counts = BTreeMap::<String, usize>::new();
        for transition in 0..1024 {
            let Some((payload, continuation, argument, history)) =
                decode_b06_call_input_any_tag(&widened)
            else {
                widened_failure = Some(transition);
                break;
            };
            let arguments = spine_arguments(&widened);
            let tag = arguments[0];
            let tag_signature = first_argument_spine_signature(tag, 10);
            let continuation_signature = first_argument_spine_signature(&continuation, 10);
            let tag_operands_signature = if trace_tag_shapes {
                spine_operand_signature(tag)
            } else {
                String::new()
            };
            let continuation_operands_signature = if trace_tag_shapes {
                spine_operand_signature(&continuation)
            } else {
                String::new()
            };
            let payload_role_signature = if trace_tag_shapes {
                bounded_spine_operand_signature(&payload)
            } else {
                String::new()
            };
            let argument_role_signature = if trace_tag_shapes {
                bounded_spine_operand_signature(&argument)
            } else {
                String::new()
            };
            if trace_tag_shapes {
                *signature_state_counts
                    .entry(format!("{tag_signature} | {continuation_signature}"))
                    .or_default() += 1;
                *refined_state_counts
                    .entry(format!("{tag_operands_signature} | {continuation_operands_signature}"))
                    .or_default() += 1;
                *payload_state_counts
                    .entry(format!(
                        "{tag_operands_signature} | P:{payload_role_signature} | C:{continuation_operands_signature} | A:{argument_role_signature}"
                    ))
                    .or_default() += 1;
            }
            if trace_tag_shapes && transition < 24 {
                println!(
                    "archive_wrapped_payload_tag_shape\tseed={label}\ttransition={transition}\thistory={}",
                    history.len()
                );
                println!(
                    "  tag={} continuation={}",
                    first_argument_spine_signature(tag, 10),
                    first_argument_spine_signature(&continuation, 10)
                );
            }
            let mut tag_head = tag;
            while let Expr::App(left, _) = tag_head {
                tag_head = left;
            }
            let tag_is_s_head = *tag_head == Expr::S;
            let tag_spine_arity = spine_arguments(tag).len();
            match tag_head {
                Expr::S => tag_spine_head_s += 1,
                Expr::Var(_) => tag_spine_head_var += 1,
                Expr::App(_, _) => unreachable!("spine head cannot be an application"),
            }
            tag_spine_arity_buckets[tag_spine_arity.min(3)] += 1;
            let tag_kind = match arguments[0] {
                Expr::S => {
                    tag_s += 1;
                    0
                }
                Expr::App(_, _) => {
                    tag_app += 1;
                    1
                }
                Expr::Var(_) => {
                    tag_var += 1;
                    2
                }
            };
            let mut continuation_head = &continuation;
            while let Expr::App(left, _) = continuation_head {
                continuation_head = left;
            }
            if *continuation_head == Expr::S && spine_arguments(&continuation).len() >= 2 {
                continuation_condition += 1;
            }
            let Some((first, first_address)) = lo_step_with_address(&widened) else {
                widened_failure = Some(transition);
                break;
            };
            if transition == 0 {
                first_address_example = first_address.clone();
            }
            if first_address == "L".repeat(history.len() + 1) {
                first_at_expected_prefix += 1;
            }
            first_all_left += if first_address.chars().all(|c| c == 'L') {
                1
            } else {
                0
            };
            max_first_depth = max_first_depth.max(first_address.len());
            let Some((next, second_address)) = lo_step_with_address(&first) else {
                widened_failure = Some(transition);
                break;
            };
            if transition == 0 {
                second_address_example = second_address.clone();
            }
            let tag_prefix = "L".repeat(history.len() + 3);
            if tag_is_s_head
                && second_address == "L".repeat(tag_spine_arity + history.len())
            {
                second_at_s_head_expected_prefix += 1;
            }
            if second_address == tag_prefix {
                second_at_tag_prefix += 1;
            } else if second_address.starts_with(&tag_prefix) {
                second_below_tag_prefix += 1;
            }
            second_all_left += if second_address.chars().all(|c| c == 'L') {
                1
            } else {
                0
            };
            max_second_depth = max_second_depth.max(second_address.len());
            widened = next;
            if decode_b06_call_input_any_tag(&widened).is_some() {
                let next_arguments = spine_arguments(&widened);
                let next_tag_kind = match next_arguments[0] {
                    Expr::S => 0,
                    Expr::App(_, _) => 1,
                    Expr::Var(_) => 2,
                };
                tag_transition_counts[tag_kind][next_tag_kind] += 1;
                if trace_tag_shapes {
                    let (next_payload, next_continuation, next_argument, _) =
                        decode_b06_call_input_any_tag(&widened).unwrap();
                    let next_tag_signature =
                        first_argument_spine_signature(next_arguments[0], 10);
                    let next_continuation_signature =
                        first_argument_spine_signature(&next_continuation, 10);
                    *signature_transition_counts
                        .entry(format!(
                            "({tag_signature} | {continuation_signature}) -> ({next_tag_signature} | {next_continuation_signature})"
                        ))
                        .or_default() += 1;
                    *refined_transition_counts
                        .entry(format!(
                            "({tag_operands_signature} | {continuation_operands_signature}) -> ({} | {})",
                            spine_operand_signature(next_arguments[0]),
                            spine_operand_signature(&next_continuation)
                        ))
                        .or_default() += 1;
                    *payload_transition_counts
                        .entry(format!(
                            "({tag_operands_signature} | P:{payload_role_signature} | C:{continuation_operands_signature} | A:{argument_role_signature}) -> ({} | P:{} | C:{} | A:{})",
                            spine_operand_signature(next_arguments[0]),
                            bounded_spine_operand_signature(&next_payload),
                            spine_operand_signature(&next_continuation),
                            bounded_spine_operand_signature(&next_argument)
                        ))
                        .or_default() += 1;
                }
            }
            widened_transitions += 1;
            widened_max_leaves = widened_max_leaves.max(leaves(&widened));
            if leaves(&widened) > 500_000 {
                widened_failure = Some(transition + 1);
                break;
            }
        }
        println!(
            "archive_wrapped_payload_arbitrary_tag_probe\tinitial_payload={label}\tdecoded_transitions={widened_transitions}\tfirst_decode_failure={widened_failure:?}\ttags_s_app_var={tag_s}/{tag_app}/{tag_var}\ttag_heads_s_var={tag_spine_head_s}/{tag_spine_head_var}\ttag_spine_arity_0_1_2_3plus={tag_spine_arity_buckets:?}\ttag_transition_s_app_var={:?}\tcontinuation_condition={continuation_condition}\tfirst_at_expected_prefix={first_at_expected_prefix}\tsecond_at_s_head_expected_prefix={second_at_s_head_expected_prefix}\tsecond_at_tag_prefix_or_below={second_at_tag_prefix}/{second_below_tag_prefix}\tall_left_steps_first_second={first_all_left}/{second_all_left}\tmax_depth_first_second={max_first_depth}/{max_second_depth}\tfirst_address_pair={first_address_example:?}/{second_address_example:?}\tmax_leaves={widened_max_leaves}\tmarker_occurrences={}",
            tag_transition_counts,
            occurrences(&widened, 77)
        );
        if trace_tag_shapes {
            println!("archive_wrapped_payload_signature_states\tseed={label}\t{signature_state_counts:?}");
            println!("archive_wrapped_payload_signature_transitions\tseed={label}\t{signature_transition_counts:?}");
            println!("archive_wrapped_payload_refined_states\tseed={label}\tcount={}", refined_state_counts.len());
            println!("archive_wrapped_payload_refined_transitions\tseed={label}\tcount={}", refined_transition_counts.len());
            println!("archive_wrapped_payload_payload_states\tseed={label}\tcount={}", payload_state_counts.len());
            println!("archive_wrapped_payload_payload_transitions\tseed={label}\tcount={}", payload_transition_counts.len());
        }
    }
}

fn main() {
    if std::env::args().any(|arg| arg == "--archive-counter-stack-bit-dispatcher-zero-only") {
        archive_counter_stack_bit_dispatcher_zero_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-bit-dispatcher-one-only") {
        archive_counter_stack_bit_dispatcher_one_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-indexed-tower-stack-push-cycle-only") {
        archive_indexed_tower_stack_push_cycle_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-branch-to-indexed-push-reentry-only") {
        archive_branch_to_indexed_push_reentry_probe();
        return;
    }
    if let Some(iterations) = std::env::args()
        .find_map(|arg| {
            arg.strip_prefix("--b06-depth-raise-iterations=")
                .map(str::to_owned)
        })
    {
        b06_step234_depth_raise_trace(
            iterations.parse().expect("iteration count is a natural number"),
        );
        return;
    }
    if std::env::args().any(|arg| arg == "--b06-reentry-through-fifth-only") {
        archive_wrapped_payload_reentry_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--three-state-dispatch-synthesis-only") {
        b06_three_state_dispatch_synthesis_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--three-state-dispatch-transfer-only") {
        b06_three_state_dispatch_transfer_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--synthesized-three-state-dispatch-transfer-only") {
        b06_synthesized_dispatch_transfer_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--dispatch-frame-growth-only") {
        b06_dispatch_growth_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--dispatch-resumed-transition-only") {
        b06_dispatch_resumed_transition_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--stable-first-step-observer-synthesis-only") {
        b06_stable_first_step_observer_synthesis_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--stable-candidate-trace-only") {
        b06_stable_candidate_trace_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--dispatch-candidate-positive-growth-only") {
        b06_dispatch_candidate_positive_growth_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--full-trace-stable-observer-synthesis-only") {
        b06_full_trace_stable_observer_synthesis_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--cross-suffix-stable-observer-synthesis-only") {
        b06_cross_suffix_stable_observer_synthesis_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--cross-suffix-candidate-growth-only") {
        b06_cross_suffix_candidate_growth_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--injective-context-observer-synthesis-only") {
        b06_injective_context_observer_synthesis_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-relay-distinct-payloads-only") {
        archive_relay_distinct_payload_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-zero-history-follow-on-only") {
        archive_zero_history_follow_on_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-positive-reentry-follow-on-only") {
        archive_positive_reentry_follow_on_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-zero-frame-self-only") {
        archive_zero_frame_self_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-bpower-queue-bridge-only") {
        archive_bpower_queue_bridge_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-mixed-control-only") {
        archive_mixed_control_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-two-phase-state-only") {
        archive_counter_stack_phase_probe();
        return;
    }
    if std::env::args().any(|arg| {
        arg == "--archive-counter-stack-entry-only"
            || arg == "--archive-counter-stack-increment-only"
    }) {
        archive_counter_stack_invocation_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-relevel-scan-only") {
        archive_counter_stack_relevel_scan_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-repeat-entry-scan-only") {
        archive_counter_stack_repeat_entry_scan_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-pop-only") {
        archive_counter_stack_pop_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-pop-next-head-only") {
        archive_counter_stack_pop_next_head_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-first-zero-only") {
        archive_counter_stack_first_zero_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-first-zero-eleventh-only") {
        archive_first_zero_eleventh_probe();
        return;
    }
    if std::env::args().any(|arg| {
        arg == "--archive-positive-twolevel-eighteenth-only"
            || arg == "--archive-positive-twolevel-sixteenth-only"
            || arg == "--archive-positive-twolevel-fifteenth-only"
            || arg == "--archive-positive-twolevel-eleventh-only"
    }) {
        archive_positive_twolevel_eighteenth_boundary_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-positive-twolevel-stack-reentry-27-only") {
        archive_positive_twolevel_stack_reentry_27_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-positive-twolevel-iterated-reentry-only") {
        archive_positive_twolevel_iterated_reentry_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-positive-branch-exact-only") {
        archive_counter_stack_positive_branch_exact_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-branch-at-level-only") {
        archive_counter_stack_branch_at_level_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-bpower-handoff-only") {
        archive_counter_stack_bpower_handoff_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-first-zero-at-level-only") {
        archive_counter_stack_first_zero_at_level_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-selector-only") {
        archive_counter_stack_selector_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-selector-follow-on-only")
        || std::env::args().any(|arg| arg == "--archive-two-zero-handoff-only")
        || std::env::args().any(|arg| arg == "--archive-three-zero-trace-only")
        || std::env::args().any(|arg| arg == "--archive-mixed-zero-history-only")
        || std::env::args().any(|arg| arg == "--archive-target-indexed-history-screen-only")
    {
        archive_counter_stack_selector_follow_on_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-first-zero-counts-only") {
        archive_counter_stack_first_zero_counts_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-zero-target-delayed-only") {
        archive_counter_stack_zero_target_delayed_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-targeted-branch-only") {
        archive_counter_stack_targeted_branch_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-counter-stack-cross-target-bridge-only") {
        archive_counter_stack_cross_target_bridge_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-stack-counter-bridge-only") {
        archive_stack_counter_bridge_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-conditional-update-only") {
        archive_conditional_update_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-zero-stack-sentinel-only") {
        archive_zero_stack_sentinel_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--archive-zero-counter-reset-only") {
        archive_zero_counter_reset_probe();
        return;
    }
    if std::env::args().any(|arg| {
        arg == "--archive-wrapped-payload-reentry-only" || arg == "--b06-fourth-reentry-only"
    }) {
        archive_wrapped_payload_reentry_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--full-trace-zero-positive-observer-synthesis-only") {
        b06_full_trace_zero_positive_observer_synthesis_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--retained-zero-history-alternates-only") {
        retained_zero_history_alternate_probe_only();
        return;
    }
    if std::env::args().any(|arg| arg == "--retained-zero-history-closed-alternates-only") {
        retained_zero_history_closed_alternates_probe_only();
        return;
    }
    if std::env::args().any(|arg| arg == "--retained-zero-history-closed-replay-only") {
        retained_zero_history_closed_replay_probe_only();
        return;
    }
    if std::env::args().any(|arg| arg == "--terminal-queue-return-only") {
        zero_cell_tower_pair_terminal_macro_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--terminal-internal-only") {
        terminal_macro_internal_trace_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--terminal-second-dispatch-only") {
        terminal_second_dispatch_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--canonical-alternate-step-only") {
        canonical_alternate_step_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--zero-boundary-only") {
        terminal_zero_boundary_probe();
        return;
    }
    if std::env::args().any(|arg| arg == "--terminal-stage-only") {
        terminal_parameter_snapshot_probe();
        terminal_fixed_seed_runtime_probe();
        terminal_positive_macro_probe();
        terminal_zero_boundary_probe();
        return;
    }
    bounded_dispatch_closure_probe();
    derived_cell_generic_probe();
    tower_cell_decrement_probe();
    tower_countdown_sequence_probe();
    zero_cell_control_handoff_probe();
    zero_cell_post_handoff_probe();
    zero_cell_saturated_control_probe();
    zero_cell_partial_control_probe();
    zero_cell_single_argument_control_probe();
    zero_cell_spine_arity_probe();
    zero_cell_tower_pair_reentry_probe();
    zero_cell_tower_pair_j1_extension_probe();
    zero_cell_tower_pair_j_gt_one_probe();
    zero_cell_tower_pair_terminal_macro_probe();
    terminal_macro_internal_trace_probe();
    terminal_parameter_snapshot_probe();
    terminal_fixed_seed_runtime_probe();
    terminal_positive_macro_probe();
    terminal_zero_boundary_probe();
    zero_cell_control_tree_probe();
    const MAX_LEVEL: usize = 8;
    let x = Expr::Var(0);
    let passive_register = Expr::Var(1);

    for n in 0..=MAX_LEVEL {
        if n == 0 {
            let callback = reduce_exactly(archive_invoke(n, x.clone()), 9);
            assert_eq!(callback, expected_zero_callback(x.clone()));
            assert_eq!(head_var(&callback), Some(0));
            assert!(occurrences(&callback, 0) > 0);

            let callback_with_register = reduce_exactly(
                app(archive_invoke(n, x.clone()), passive_register.clone()),
                9,
            );
            assert_eq!(
                callback_with_register,
                app(expected_zero_callback(x.clone()), passive_register.clone())
            );
            assert_eq!(occurrences(&callback_with_register, 1), 1);
            assert_eq!(spine_arity(&callback), 3);
            println!(
                "archive_zero_callback\tlo_steps=9\tselected_head_var={:?}\tmarker_occurrences={}\tregister_occurrences={}\tspine_arity={}\tleaves={}",
                head_var(&callback),
                occurrences(&callback, 0),
                occurrences(&callback_with_register, 1),
                spine_arity(&callback),
                leaves(&callback)
            );
        }
        let expected = if n == 0 {
            expected_zero(x.clone())
        } else {
            expected_positive(n - 1, x.clone())
        };
        let steps = if n == 0 { 6 } else { 4 };
        let actual = reduce_exactly(archive_invoke(n, x.clone()), steps);
        assert_eq!(actual, expected, "archive selector n={n}");
        if n == 0 {
            assert_eq!(head_var(&actual), None);
        } else {
            assert_eq!(head_var(&actual), Some(0));
        }
        assert!(occurrences(&actual, 0) > 0, "continuation erased at n={n}");
        let actual_with_register = reduce_exactly(
            app(archive_invoke(n, x.clone()), passive_register.clone()),
            steps,
        );
        assert_eq!(
            actual_with_register,
            app(expected.clone(), passive_register.clone()),
            "register suffix changed at n={n}"
        );
        assert_eq!(occurrences(&actual_with_register, 1), 1);
        assert_eq!(spine_arity(&actual), if n == 0 { 5 } else { 2 });
        println!(
            "archive_dispatch_n={n}\tlo_steps={steps}\tselected_head_var={:?}\tmarker_occurrences={}\tregister_occurrences={}\tspine_arity={}\tleaves={}",
            head_var(&actual),
            occurrences(&actual, 0),
            occurrences(&actual_with_register, 1),
            spine_arity(&actual),
            leaves(&actual)
        );
    }

    let mut positive_relays = 0;
    let mut positive_followups = 0;
    for outer in 1..=MAX_LEVEL {
        for next in 0..=3 {
            let continuation = archive_frame(next);
            let step = app(Expr::S, continuation.clone());
            let seed = app(tower(outer + 1), step.clone());
            let payload = app(app(tower(outer - 1), step), seed.clone());
            let recursive_arg = app(seed, payload.clone());
            let actual = reduce_exactly(
                app(
                    archive_invoke(outer, continuation),
                    passive_register.clone(),
                ),
                5,
            );
            let expected = apply(
                archive_active(next, payload.clone()),
                [recursive_arg.clone(), passive_register.clone()],
            );
            assert_eq!(actual, expected, "positive relay outer={outer} next={next}");
            assert_eq!(occurrences(&actual, 1), 1);
            let next_result;
            let next_steps;
            if next == 0 {
                let second_seed = app(tower(1), payload.clone());
                let second_tail = apply(
                    payload.clone(),
                    [app(b(), payload.clone()), second_seed.clone()],
                );
                next_result = app(
                    app(second_seed.clone(), second_tail.clone()),
                    app(app(payload.clone(), second_seed), second_tail),
                );
                next_steps = 5;
            } else {
                let second_seed = app(tower(next + 1), payload.clone());
                let second_predecessor =
                    app(app(tower(next - 1), payload.clone()), second_seed.clone());
                next_result = app(app(payload.clone(), second_seed), second_predecessor);
                next_steps = 2;
            }
            let expected_followup = apply(
                next_result,
                [recursive_arg.clone(), passive_register.clone()],
            );
            let actual_followup = reduce_exactly(actual.clone(), next_steps);
            assert_eq!(
                actual_followup, expected_followup,
                "positive relay follow-up outer={outer} next={next}"
            );
            assert_eq!(occurrences(&actual_followup, 1), 1);
            positive_relays += 1;
            positive_followups += 1;
        }
    }

    let mut zero_relays = 0;
    let mut zero_followups = 0;
    for next in 0..=3 {
        let continuation = archive_frame(next);
        let step = app(Expr::S, continuation.clone());
        let seed = app(tower(1), step.clone());
        let tail = apply(step.clone(), [app(b(), step.clone()), seed.clone()]);
        let payload = app(app(tower(0), step.clone()), tail.clone());
        let recursive_arg = app(tail.clone(), payload.clone());
        let copied_tail = app(app(step, seed), tail);
        let actual = reduce_exactly(
            app(archive_invoke(0, continuation), passive_register.clone()),
            10,
        );
        let expected = apply(
            archive_active(next, payload.clone()),
            [
                recursive_arg.clone(),
                copied_tail.clone(),
                passive_register.clone(),
            ],
        );
        assert_eq!(actual, expected, "zero relay next={next}");
        assert_eq!(occurrences(&actual, 1), 1);
        let second_result;
        let second_steps;
        if next == 0 {
            let second_seed = app(tower(1), payload.clone());
            let second_tail = apply(
                payload.clone(),
                [app(b(), payload.clone()), second_seed.clone()],
            );
            second_result = app(
                app(second_seed.clone(), second_tail.clone()),
                app(app(payload.clone(), second_seed), second_tail),
            );
            second_steps = 5;
        } else {
            let second_seed = app(tower(next + 1), payload.clone());
            let second_predecessor =
                app(app(tower(next - 1), payload.clone()), second_seed.clone());
            second_result = app(app(payload.clone(), second_seed), second_predecessor);
            second_steps = 2;
        }
        let expected_followup = apply(
            second_result,
            [
                recursive_arg.clone(),
                copied_tail.clone(),
                passive_register.clone(),
            ],
        );
        let actual_followup = reduce_exactly(actual.clone(), second_steps);
        assert_eq!(
            actual_followup, expected_followup,
            "zero relay follow-up next={next}"
        );
        assert_eq!(occurrences(&actual_followup, 1), 1);
        zero_relays += 1;
        zero_followups += 1;
    }
    println!(
        "archive_continuation_relays\tpositive={positive_relays}\tzero={zero_relays}\tpositive_followup={positive_followups}\tzero_followup={zero_followups}\tregister_occurrences=1"
    );

    let mut positive_decrements = 0;
    for frame_level in 1..=4 {
        for k in 1..=3 {
            let seed = Expr::Var(2);
            let current = archive_payload(k + 1, frame_level, seed.clone());
            let predecessor = archive_payload(k, frame_level, seed.clone());
            let outer_seed = app(tower(frame_level + 1), current.clone());
            let outer_predecessor = app(
                app(tower(frame_level - 1), current.clone()),
                outer_seed.clone(),
            );
            let history = [
                app(seed, predecessor.clone()),
                outer_seed,
                outer_predecessor,
            ];
            let expected = apply(
                archive_active(frame_level, predecessor),
                history.into_iter().chain([passive_register.clone()]),
            );
            let actual = reduce_exactly(
                apply(
                    archive_active(frame_level, current),
                    [passive_register.clone()],
                ),
                6,
            );
            assert_eq!(
                actual, expected,
                "positive payload decrement q={frame_level} k={k}"
            );
            assert_eq!(occurrences(&actual, 1), 1);
            positive_decrements += 1;
        }
    }

    let mut zero_decrements = 0;
    for k in 1..=4 {
        let seed = Expr::Var(2);
        let current = archive_payload(k + 1, 0, seed.clone());
        let predecessor = archive_payload(k, 0, seed.clone());
        let outer_seed = app(tower(1), current.clone());
        let tail = app(
            app(current.clone(), app(b(), current.clone())),
            outer_seed.clone(),
        );
        let outer_predecessor = app(app(tower(0), current.clone()), tail.clone());
        let selected = app(app(current.clone(), outer_seed), tail.clone());
        let history = [
            app(seed, predecessor.clone()),
            tail,
            outer_predecessor,
            selected,
        ];
        let expected = apply(
            archive_active(0, predecessor),
            history.into_iter().chain([passive_register.clone()]),
        );
        let actual = reduce_exactly(
            apply(archive_active(0, current), [passive_register.clone()]),
            11,
        );
        assert_eq!(actual, expected, "zero payload decrement k={k}");
        assert_eq!(occurrences(&actual, 1), 1);
        zero_decrements += 1;
    }
    println!(
        "archive_payload_decrements\tpositive={positive_decrements}\tpositive_lo_steps=6\tzero={zero_decrements}\tzero_lo_steps=11\tregister_occurrences=1"
    );

    let mut zero_frame_handoffs = 0;
    let mut zero_level_tail_relays = 0;
    let mut positive_level_relays = 0;
    for outer_level in 1..=4 {
        for frame_level in 0..=3 {
            for next_level in 0..=3 {
                let seed = archive_frame(next_level);
                let payload = archive_payload(0, frame_level, seed.clone());
                let outer_seed = app(tower(outer_level + 1), payload.clone());
                let outer_predecessor = app(
                    app(tower(outer_level - 1), payload.clone()),
                    outer_seed.clone(),
                );
                let step = app(Expr::S, archive_frame(frame_level));
                let tail = apply(step.clone(), [app(b(), step.clone()), seed]);
                let pending = apply(step, [archive_frame(next_level), tail.clone()]);
                let expected = apply(
                    archive_active(next_level, tail.clone()),
                    [
                        pending.clone(),
                        outer_seed.clone(),
                        outer_predecessor.clone(),
                        passive_register.clone(),
                    ],
                );
                let actual = reduce_exactly(
                    apply(
                        archive_active(outer_level, payload),
                        [passive_register.clone()],
                    ),
                    8,
                );
                assert_eq!(
                    actual, expected,
                    "zero frame handoff outer={outer_level} inner={frame_level} next={next_level}"
                );
                assert_eq!(occurrences(&actual, 1), 1);

                let followup_expected;
                let followup_steps;
                if next_level == 0 {
                    let second_seed = app(tower(1), tail.clone());
                    let second_tail =
                        apply(tail.clone(), [app(b(), tail.clone()), second_seed.clone()]);
                    let second_event =
                        apply(tail.clone(), [second_seed.clone(), second_tail.clone()]);
                    let second_predecessor = apply(tower(0), [tail.clone(), second_tail.clone()]);
                    let copied_tail = app(
                        app(b(), app(Expr::S, archive_frame(frame_level))),
                        archive_frame(0),
                    );
                    let second_result = apply(
                        archive_active(frame_level, archive_frame(0)),
                        [copied_tail, second_tail, second_predecessor, second_event],
                    );
                    followup_expected = apply(
                        second_result,
                        [
                            pending,
                            outer_seed,
                            outer_predecessor,
                            passive_register.clone(),
                        ],
                    );
                    followup_steps = 9;
                    zero_level_tail_relays += 1;
                } else {
                    let step = app(Expr::S, archive_frame(frame_level));
                    let copied_tail = app(app(b(), step), archive_frame(next_level));
                    let next_outer_seed = app(tower(next_level + 1), tail.clone());
                    let next_outer_predecessor = app(
                        app(tower(next_level - 1), tail.clone()),
                        next_outer_seed.clone(),
                    );
                    followup_expected = apply(
                        archive_active(frame_level, archive_frame(next_level)),
                        [
                            copied_tail,
                            next_outer_seed,
                            next_outer_predecessor,
                            pending,
                            outer_seed,
                            outer_predecessor,
                            passive_register.clone(),
                        ],
                    );
                    followup_steps = 4;
                    positive_level_relays += 1;
                }
                let followup = reduce_exactly(actual.clone(), followup_steps);
                assert_eq!(
                    followup, followup_expected,
                    "handoff tail follow-up outer={outer_level} inner={frame_level} next={next_level}"
                );
                assert_eq!(occurrences(&followup, 1), 1);
                zero_frame_handoffs += 1;
            }
        }
    }
    println!(
        "archive_zero_frame_handoff\tcases={zero_frame_handoffs}\tlo_steps=8\tzero_level_tail_relays={zero_level_tail_relays}\tzero_relay_lo_steps=9\tpositive_level_relays={positive_level_relays}\tpositive_relay_lo_steps=4\tregister_occurrences=1"
    );

    let mut second_dispatches = 0;
    for level in 0..=8 {
        let frame = archive_frame(0);
        let payload = app(tower(level + 2), frame.clone());
        let predecessor = apply(app(tower(level), frame.clone()), [payload.clone()]);
        let zero_seed = app(tower(1), payload.clone());
        let zero_tail = apply(
            payload.clone(),
            [app(b(), payload.clone()), zero_seed.clone()],
        );
        let event = apply(payload.clone(), [zero_seed.clone(), zero_tail.clone()]);
        let expected = apply(
            app(zero_seed, zero_tail),
            [event, predecessor, passive_register.clone()],
        );
        let actual = reduce_exactly(
            apply(archive_active(level + 1, frame), [passive_register.clone()]),
            8,
        );
        assert_eq!(actual, expected, "second dispatch level={}", level + 1);
        assert_eq!(spine_arity(&actual), 7);
        assert_eq!(occurrences(&actual, 1), 1);
        second_dispatches += 1;
    }
    println!(
        "archive_positive_frame_second_dispatch\tcases={second_dispatches}\tlo_steps=8\tcore_endpoint_spine_arity=5\twith_predecessor_and_marker_spine_arity=7\tframe_spine_arity=2\tregister_occurrences=1"
    );

    let mut endpoint_shifts = 0;
    for level in 0..=8 {
        let frame = archive_frame(0);
        let payload = app(tower(level + 2), frame.clone());
        let seed = app(tower(1), payload.clone());
        let tail = apply(payload.clone(), [app(b(), payload.clone()), seed.clone()]);
        let event = apply(payload.clone(), [seed.clone(), tail.clone()]);
        let intermediate = apply(app(tower(0), payload.clone()), [tail.clone()]);
        let next_predecessor = apply(app(tower(level + 1), frame), [tail.clone()]);
        let next_seed = app(tower(1), tail.clone());
        let next_tail = apply(tail.clone(), [app(b(), tail.clone()), next_seed.clone()]);
        let next_event = apply(tail.clone(), [next_seed.clone(), next_tail.clone()]);
        let expected = apply(
            app(app(next_seed, next_tail), next_event),
            [
                next_predecessor,
                intermediate,
                event.clone(),
                passive_register.clone(),
            ],
        );
        let actual = reduce_exactly(
            apply(app(app(seed, tail), event), [passive_register.clone()]),
            10,
        );
        assert_eq!(actual, expected, "endpoint shift level={}", level + 1);
        assert_eq!(occurrences(&actual, 1), 1);
        endpoint_shifts += 1;
    }
    println!(
        "archive_zero_endpoint_shift\tcases={endpoint_shifts}\tlo_steps=10\tnew_payload=prior_zero_tail\tretained_history_terms=3\tregister_occurrences=1"
    );

    let mut nested_endpoint_shifts = 0;
    let mut trace_signatures: Vec<(usize, Vec<(usize, usize, usize)>)> = Vec::new();
    for level in 0..=3 {
        let frame = archive_frame(0);
        let payload = app(tower(level + 2), frame.clone());
        let (seed1, tail1, event1, _) = zero_endpoint_parts(&payload);
        let intermediate1 = apply(app(tower(0), payload.clone()), [tail1.clone()]);
        let predecessor1 = apply(app(tower(level + 1), frame), [tail1.clone()]);
        let first_history = [predecessor1, intermediate1, event1.clone()];

        let first_arg = app(b(), payload.clone());
        let (_, retained_tail, retained_event, _) = zero_endpoint_parts(&tail1);
        let retained_intermediate = apply(app(tower(0), tail1.clone()), [retained_tail.clone()]);
        let (_, _, _, endpoint2) = zero_endpoint_parts(&first_arg);
        let predecessor2 = apply(app(tower(level + 1), archive_frame(0)), [first_arg.clone()]);
        let expected_history = [
            predecessor2,
            seed1,
            retained_tail,
            retained_intermediate,
            retained_event,
            first_history[0].clone(),
            first_history[1].clone(),
            first_history[2].clone(),
            passive_register.clone(),
        ];
        let start = apply(zero_endpoint_parts(&payload).3, [passive_register.clone()]);
        let expected_first = apply(
            zero_endpoint_parts(&tail1).3,
            first_history
                .iter()
                .cloned()
                .chain([passive_register.clone()]),
        );
        let actual_first = reduce_exactly(start.clone(), 10);
        assert_eq!(
            actual_first, expected_first,
            "first endpoint shift level={level}"
        );

        let expected = apply(endpoint2, expected_history.clone());
        let actual = reduce_exactly(actual_first, 10);
        if actual != expected {
            panic!(
                "nested endpoint mismatch level={level} actual_leaves={} expected_leaves={} actual_spine={:?} expected_spine={:?} actual_register={} expected_register={}",
                leaves(&actual), leaves(&expected),
                spine_argument_leaf_counts(&actual),
                spine_argument_leaf_counts(&expected),
                occurrences(&actual, 1), occurrences(&expected, 1),
            );
        }
        assert_eq!(
            reduce_exactly(start, 20),
            expected,
            "20-step shift level={level}"
        );
        assert_eq!(occurrences(&actual, 1), 1);

        let (_, tail_q, event_q, _) = zero_endpoint_parts(&first_arg);
        let middle_q = apply(app(tower(0), first_arg.clone()), [tail_q.clone()]);
        let copied_middle = app(app(payload.clone(), tail_q.clone()), middle_q.clone());
        let core_four = apply(
            tail_q.clone(),
            [middle_q.clone(), copied_middle.clone(), event_q.clone()],
        );
        let expected_four = apply(core_four, expected_history.clone());
        let after_four = reduce_exactly(actual, 4);
        assert_eq!(
            after_four, expected_four,
            "four-step BP endpoint level={level}"
        );
        if level == 0 {
            retained_zero_history_alternate_probe(&after_four);
        }
        println!(
            "archive_endpoint_to_BP\tlevel={level}\tpost_20_steps_leaves={}\tpost_24_steps_leaves={}\tpost_24_spine={}\tregister_occurrences={}",
            leaves(&expected),
            leaves(&after_four),
            spine_arity(&after_four),
            occurrences(&after_four, 1),
        );
        if level <= 3 {
            let mut probe = after_four;
            let mut prior_states = Vec::new();
            let mut window_samples: Vec<(usize, Vec<Expr>)> = Vec::new();
            let mut redex_samples: Vec<(usize, Vec<Expr>)> = Vec::new();
            let mut first_exact_repeat = None;
            let mut all_redexes_on_left_spine = true;
            let mut maximum_redex_depth = 0usize;
            let mut labels: Vec<(&str, &Expr)> = vec![
                ("P", &payload),
                ("Q", &first_arg),
                ("R", &tail_q),
                ("M", &middle_q),
                ("C", &copied_middle),
                ("E", &event_q),
            ];
            labels.extend(expected_history.iter().enumerate().map(|(i, term)| {
                (
                    match i {
                        0 => "h0",
                        1 => "h1",
                        2 => "h2",
                        3 => "h3",
                        4 => "h4",
                        5 => "h5",
                        6 => "h6",
                        7 => "h7",
                        _ => "h8",
                    },
                    term,
                )
            }));
            for offset in 0..=128 {
                let node_count = leaves(&probe);
                if let Some(first) = prior_states.iter().position(|old| old == &probe) {
                    first_exact_repeat.get_or_insert((first, offset));
                }
                println!(
                    "archive_BP_followup\tlevel={level}\tstep={offset}\tleaves={node_count}\tspine={}\tregister_occurrences={}",
                    spine_arity(&probe),
                    occurrences(&probe, 1),
                );
                if offset == 128 || node_count > 250_000 {
                    println!(
                        "archive_BP_orbit_summary\tlevel={level}\tsteps={offset}\tsampled_states={}\tfirst_exact_state_repeat={first_exact_repeat:?}\tall_redexes_on_left_spine={all_redexes_on_left_spine}\tmaximum_redex_depth={maximum_redex_depth}\tleaf_cap_hit={}",
                        prior_states.len() + 1,
                        node_count > 250_000,
                    );
                    let mut triple_occurrences: HashMap<(Expr, Expr, Expr), Vec<usize>> =
                        HashMap::new();
                    for (sampled_offset, triple) in &redex_samples {
                        triple_occurrences
                            .entry((triple[0].clone(), triple[1].clone(), triple[2].clone()))
                            .or_default()
                            .push(*sampled_offset);
                    }
                    let mut repeated_triples = triple_occurrences
                        .values()
                        .filter(|offsets| offsets.len() > 1)
                        .cloned()
                        .collect::<Vec<_>>();
                    repeated_triples.sort();
                    println!(
                        "archive_BP_repeated_redex_triples\tlevel={level}\tunique_repeated={}\toffsets={:?}",
                        repeated_triples.len(),
                        repeated_triples,
                    );
                    let context_pairs = [
                        (14, 22),
                        (22, 30),
                        (16, 24),
                        (24, 32),
                        (42, 50),
                        (50, 58),
                        (58, 66),
                        (44, 52),
                        (52, 60),
                        (60, 68),
                        (78, 86),
                        (86, 94),
                        (94, 102),
                        (102, 110),
                        (80, 88),
                        (88, 96),
                        (96, 104),
                        (104, 112),
                    ];
                    let mut context_growth = Vec::new();
                    for (earlier, later) in context_pairs {
                        let before = spine_arguments(&prior_states[earlier]);
                        let after = spine_arguments(&prior_states[later]);
                        let before_context = &before[3..];
                        let after_context = &after[3..];
                        let common_prefix = before_context
                            .iter()
                            .zip(after_context)
                            .take_while(|(left, right)| left == right)
                            .count();
                        let common_suffix = before_context
                            .iter()
                            .rev()
                            .zip(after_context.iter().rev())
                            .take_while(|(left, right)| left == right)
                            .count();
                        let single_head_rewrite = before_context.len() >= 1
                            && after_context.len() >= 4
                            && before_context[1..] == after_context[4..];
                        let old_head = before_context
                            .first()
                            .map(|term| {
                                format!("{}:{}", leaves(term), pretty_labeled(term, &labels, 3))
                            })
                            .unwrap_or_else(|| "none".to_string());
                        let new_block = after_context
                            .iter()
                            .take(4)
                            .map(|term| {
                                format!("{}:{}", leaves(term), pretty_labeled(term, &labels, 3))
                            })
                            .collect::<Vec<_>>();
                        context_growth.push(format!(
                            "{earlier}->{later}:depth={}->{},spine={}->{},redex_same={},context_common_prefix={common_prefix},context_common_suffix={common_suffix},single_head_rewrite={single_head_rewrite},old_head={old_head},new_block={new_block:?}",
                            before.len() - 3,
                            after.len() - 3,
                            before.len(),
                            after.len(),
                            before[..3] == after[..3],
                        ));
                    }
                    println!(
                        "archive_BP_repeated_state_contexts\tlevel={level}\ttransitions={context_growth:?}"
                    );
                    if level == 0 {
                        let before = spine_arguments(&prior_states[14]);
                        let after = spine_arguments(&prior_states[22]);
                        println!(
                            "archive_BP_queue_macro_terms\tredex={:?}\told_cell={}\tnew_block={:?}",
                            before[..3]
                                .iter()
                                .map(|term| pretty_labeled(term, &labels, 12))
                                .collect::<Vec<_>>(),
                            pretty_labeled(before[3], &labels, 8),
                            after[3..7]
                                .iter()
                                .map(|term| pretty_labeled(term, &labels, 6))
                                .collect::<Vec<_>>(),
                        );
                        let base = &prior_states[14];
                        let base_spine = spine_arguments(base);
                        for (name, input) in [
                            ("variable", Expr::Var(2)),
                            ("S", Expr::S),
                            ("B", b()),
                            ("T0", tower(0)),
                            ("T1", tower(1)),
                            ("frame0", archive_frame(0)),
                        ] {
                            let dispatch_cell = input.clone();
                            let dispatch_x = app(b(), first_arg.clone());
                            let dispatch_y = app(tower(1), dispatch_x.clone());
                            let dispatch_z =
                                app(app(tower(0), dispatch_x.clone()), dispatch_cell.clone());
                            let dispatch_start = apply(
                                app(
                                    app(app(Expr::S, Expr::S), dispatch_x.clone()),
                                    dispatch_y.clone(),
                                ),
                                [dispatch_cell.clone()],
                            );
                            let dispatch_body = app(
                                app(dispatch_cell.clone(), dispatch_z.clone()),
                                app(app(first_arg.clone(), dispatch_cell.clone()), dispatch_z),
                            );
                            let dispatch_retained =
                                app(app(dispatch_x.clone(), dispatch_y.clone()), dispatch_cell);
                            assert_eq!(
                                reduce_exactly(dispatch_start, 6),
                                app(dispatch_body, dispatch_retained),
                                "six-step symbolic queue-cell interface input={name}",
                            );
                            if name == "S" {
                                let z = app(app(tower(0), dispatch_x.clone()), Expr::S);
                                let v = app(app(dispatch_x.clone(), dispatch_y.clone()), Expr::S);
                                let w = app(app(first_arg.clone(), Expr::S), z.clone());
                                let expected = app(app(z, v.clone()), app(w, v));
                                assert_eq!(
                                    reduce_exactly(
                                        apply(
                                            app(
                                                app(app(Expr::S, Expr::S), dispatch_x.clone(),),
                                                dispatch_y.clone(),
                                            ),
                                            [Expr::S],
                                        ),
                                        7,
                                    ),
                                    expected,
                                    "seven-step S-cell transition",
                                );
                            } else if name == "B" {
                                let z = app(app(tower(0), dispatch_x.clone()), b());
                                let v = app(app(dispatch_x.clone(), dispatch_y.clone()), b());
                                let w = app(app(first_arg.clone(), b()), z.clone());
                                let expected = app(app(w.clone(), v.clone()), app(app(z, w), v));
                                assert_eq!(
                                    reduce_exactly(
                                        apply(
                                            app(
                                                app(app(Expr::S, Expr::S), dispatch_x.clone(),),
                                                dispatch_y.clone(),
                                            ),
                                            [b()],
                                        ),
                                        8,
                                    ),
                                    expected,
                                    "eight-step B-cell transition",
                                );
                            }
                            let prefix = truncate_spine(base, 4);
                            let mut isolated = replace_spine_argument(&prefix, 3, input.clone());
                            let mut isolated_addresses = Vec::new();
                            for _ in 0..24 {
                                let Some((next, address)) = lo_step_with_address(&isolated) else {
                                    break;
                                };
                                isolated_addresses.push(address.len());
                                isolated = next;
                            }
                            println!(
                                "archive_BP_isolated_queue_cell\tinput={name}\tsteps={}\taddresses={isolated_addresses:?}\tspine_args={:?}\tterm={}",
                                isolated_addresses.len(),
                                spine_argument_leaf_counts(&isolated),
                                pretty_labeled(&isolated, &labels, 8),
                            );
                            let mut candidate = replace_spine_argument(base, 3, input);
                            let mut addresses = Vec::new();
                            let mut local_redex_sizes = Vec::new();
                            let mut first_eight_redex_shapes = Vec::new();
                            let mut block_summaries = Vec::new();
                            for _ in 0..64 {
                                let Some((next, address)) = lo_step_with_address(&candidate) else {
                                    break;
                                };
                                let sizes = root_redex_argument_leaf_counts(at_address(
                                    &candidate, &address,
                                ))
                                .expect("selected path address points to an S redex");
                                if addresses.len() < 8 {
                                    let (x, y, z) =
                                        root_redex_arguments(at_address(&candidate, &address))
                                            .expect("selected path address points to an S redex");
                                    first_eight_redex_shapes.push(format!(
                                        "{}:{}:{:?}",
                                        addresses.len(),
                                        address.len(),
                                        [x, y, z]
                                            .into_iter()
                                            .map(|term| pretty_labeled(term, &labels, 8))
                                            .collect::<Vec<_>>(),
                                    ));
                                }
                                addresses.push(address.len());
                                local_redex_sizes.push(sizes);
                                candidate = next;
                                if addresses.len() % 8 == 0 {
                                    block_summaries.push(format!(
                                        "{}:leaves={},spine={},args={:?}",
                                        addresses.len(),
                                        leaves(&candidate),
                                        spine_arity(&candidate),
                                        spine_argument_leaf_counts(&candidate)
                                            .into_iter()
                                            .take(8)
                                            .collect::<Vec<_>>(),
                                    ));
                                }
                            }
                            let candidate_spine = spine_arguments(&candidate);
                            let same_active_redex = candidate_spine.len() >= 3
                                && candidate_spine[..3] == base_spine[..3];
                            println!(
                                "archive_BP_queue_cell_probe\tinput={name}\tsteps={}\taddresses={addresses:?}\tspine={}	active_redex_unchanged={same_active_redex}	leaves={}",
                                addresses.len(),
                                candidate_spine.len(),
                                leaves(&candidate),
                            );
                            println!(
                                "archive_BP_queue_cell_detail\tinput={name}\tfirst_eight={first_eight_redex_shapes:?}\tblocks={block_summaries:?}\tredex_argument_sizes={local_redex_sizes:?}\tspine_args={:?}\tterm={}",
                                spine_argument_leaf_counts(&candidate),
                                pretty_labeled(&candidate, &labels, 8),
                            );
                        }
                        let (_, target_address) = lo_step_with_address(&prior_states[22])
                            .expect("baseline state 22 has a selected redex");
                        let (target_x, target_y, target_z) =
                            root_redex_arguments(at_address(&prior_states[22], &target_address))
                                .expect("baseline selected redex has an S root");
                        let target = (target_x.clone(), target_y.clone(), target_z.clone());
                        let mut derived_cells = Vec::new();
                        collect_unique_subterms(before[3], &mut derived_cells);
                        for term in &after[3..7] {
                            collect_unique_subterms(term, &mut derived_cells);
                        }
                        let mut exact_returns = Vec::new();
                        let mut completed = 0;
                        for (index, cell) in derived_cells.iter().enumerate() {
                            let mut state = replace_spine_argument(base, 3, cell.clone());
                            let mut reached_eight = true;
                            for _ in 0..8 {
                                if let Some((next, _)) = lo_step_with_address(&state) {
                                    state = next;
                                } else {
                                    reached_eight = false;
                                    break;
                                }
                            }
                            if !reached_eight {
                                continue;
                            }
                            completed += 1;
                            let Some((_, address)) = lo_step_with_address(&state) else {
                                continue;
                            };
                            let Some((x, y, z)) =
                                root_redex_arguments(at_address(&state, &address))
                            else {
                                continue;
                            };
                            if (x, y, z) == (&target.0, &target.1, &target.2) {
                                let state_spine = spine_arguments(&state);
                                let suffix_preserved =
                                    state_spine.len() >= 7 && state_spine[7..] == base_spine[4..];
                                let emitted_block = state_spine
                                    .get(3..7)
                                    .unwrap_or_default()
                                    .iter()
                                    .map(|term| pretty_labeled(term, &labels, 20))
                                    .collect::<Vec<_>>();
                                exact_returns.push(format!(
                                    "{index}:leaves={}:{}:suffix_preserved={suffix_preserved}:block={emitted_block:?}",
                                    leaves(cell),
                                    pretty_labeled(cell, &labels, 8),
                                ));
                            }
                        }
                        println!(
                            "archive_BP_derived_cell_macro_return\tcandidates={}\tcompleted_8_steps={completed}\texact_target_redex_returns={exact_returns:?}",
                            derived_cells.len(),
                        );
                    }
                    let mut common_holes = Vec::new();
                    let mut common_shapes = Vec::new();
                    for earlier_offset in 8..=11 {
                        let later_offset = earlier_offset + 28;
                        let earlier = window_samples
                            .iter()
                            .find(|(sampled, _)| *sampled == earlier_offset)
                            .expect("earlier redex window was sampled");
                        let later = window_samples
                            .iter()
                            .find(|(sampled, _)| *sampled == later_offset)
                            .expect("later redex window was sampled");
                        let triple_shapes = earlier
                            .1
                            .iter()
                            .zip(&later.1)
                            .map(|(left, right)| anti_unify(left, right, &mut common_holes))
                            .map(|shape| pretty_shape(&shape, 5))
                            .collect::<Vec<_>>();
                        common_shapes
                            .push(format!("{earlier_offset}/{later_offset}:{triple_shapes:?}"));
                    }
                    let hole_sizes = common_holes
                        .iter()
                        .map(|(left, right, hole)| {
                            format!(
                                "h{hole}:{}->{}:{}=>{}",
                                leaves(left),
                                leaves(right),
                                pretty_labeled(left, &labels, 4),
                                pretty_labeled(right, &labels, 4),
                            )
                        })
                        .collect::<Vec<_>>();
                    let mut exact_argument_links = Vec::new();
                    for window_start in [8usize, 36usize] {
                        let entries = (window_start..window_start + 4)
                            .map(|sampled_offset| {
                                window_samples
                                    .iter()
                                    .find(|(sampled, _)| *sampled == sampled_offset)
                                    .expect("window redex was sampled")
                            })
                            .collect::<Vec<_>>();
                        for left_step in 0..entries.len() {
                            for left_arg in 0..3 {
                                for right_step in left_step..entries.len() {
                                    for right_arg in (if right_step == left_step {
                                        left_arg + 1
                                    } else {
                                        0
                                    })..3
                                    {
                                        if entries[left_step].1[left_arg]
                                            == entries[right_step].1[right_arg]
                                        {
                                            exact_argument_links.push(format!(
                                                "{}.{:?}={}.{:?}",
                                                window_start + left_step,
                                                ["x", "y", "z"][left_arg],
                                                window_start + right_step,
                                                ["x", "y", "z"][right_arg],
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    println!(
                        "archive_BP_window_antiunify\tlevel={level}\tshapes={common_shapes:?}\tholes={hole_sizes:?}\texact_argument_links={exact_argument_links:?}"
                    );
                    if offset == 12 || offset == 128 {
                        println!(
                            "archive_BP_after{offset}\tspine_args={:?}\tterm={}",
                            spine_argument_leaf_counts(&probe),
                            pretty_labeled(&probe, &labels, 18),
                        );
                        for (index, argument) in spine_arguments(&probe).iter().enumerate() {
                            println!(
                                "archive_BP_after{offset}_arg\tindex={index}\tleaves={}\tshape={}",
                                leaves(argument),
                                pretty_labeled(argument, &labels, 5),
                            );
                        }
                    }
                    if prior_states.len() > 22 {
                        let q = first_arg.clone();
                        let x = app(b(), q.clone());
                        let derived_cell = apply(q, [app(b(), x.clone()), app(tower(1), x)]);
                        let mut state =
                            replace_spine_argument(&prior_states[14], 3, derived_cell.clone());
                        let (_, target_address) = lo_step_with_address(&prior_states[22])
                            .expect("baseline state 22 has a selected redex");
                        let target =
                            root_redex_arguments(at_address(&prior_states[22], &target_address))
                                .expect("baseline selected redex has an S root");
                        for cycle in 1..=6 {
                            let old_spine = spine_arguments(&state)
                                .into_iter()
                                .cloned()
                                .collect::<Vec<_>>();
                            let mut reentry_steps = None;
                            for steps in 1..=64 {
                                if leaves(&state) > 250_000 {
                                    break;
                                }
                                let Some(next) = lo_step(&state) else {
                                    break;
                                };
                                state = next;
                                let Some((_, address)) = lo_step_with_address(&state) else {
                                    break;
                                };
                                let Some(got) = root_redex_arguments(at_address(&state, &address))
                                else {
                                    break;
                                };
                                if got == target {
                                    reentry_steps = Some(steps);
                                    break;
                                }
                            }
                            let state_spine = spine_arguments(&state);
                            let block_len = state_spine
                                .len()
                                .checked_sub(3 + old_spine[4..].len())
                                .unwrap_or(0);
                            let suffix_preserved = state_spine.len()
                                >= 3 + block_len + old_spine[4..].len()
                                && state_spine[3 + block_len..]
                                    .iter()
                                    .zip(&old_spine[4..])
                                    .all(|(new, old)| *new == old);
                            let next_cell = state_spine.get(3).copied();
                            let output_cell = next_cell
                                .map(|cell| pretty_labeled(cell, &labels, 6))
                                .unwrap_or_else(|| "none".to_string());
                            println!(
                                "archive_BP_derived_cell_level_check\tlevel={level}\tcycle={cycle}\treentry_steps={reentry_steps:?}\temitted_block_len={block_len}\tsuffix_preserved={suffix_preserved}\tinput_cell_leaves={}\toutput_cell_leaves={}\toutput_cell={output_cell}\tstate_leaves={}",
                                leaves(&old_spine[3]),
                                next_cell.map_or(0, |cell| leaves(cell)),
                                leaves(&state),
                            );
                            if reentry_steps.is_none() {
                                break;
                            }
                        }
                    }
                    break;
                }
                prior_states.push(probe.clone());
                let (next, address) =
                    lo_step_with_address(&probe).expect("expected follow-up LO contraction");
                let redex_args = root_redex_argument_leaf_counts(at_address(&probe, &address))
                    .expect("selected address points to an S redex");
                let (x, y, z) = root_redex_arguments(at_address(&probe, &address))
                    .expect("selected address points to an S redex");
                let redex_triple = vec![x.clone(), y.clone(), z.clone()];
                redex_samples.push((offset, redex_triple.clone()));
                if (8..=11).contains(&offset) || (36..=39).contains(&offset) {
                    window_samples.push((offset, redex_triple));
                }
                println!(
                    "archive_BP_address\tlevel={level}\tstep={offset}\taddress={address}\tredex_arg_leaves={},{},{}\tspine_args={:?}",
                    redex_args.0,
                    redex_args.1,
                    redex_args.2,
                    spine_argument_leaf_counts(&probe),
                );
                all_redexes_on_left_spine &= address.chars().all(|side| side == 'L');
                maximum_redex_depth = maximum_redex_depth.max(address.len());
                probe = next;
            }
            trace_signatures.push((
                level,
                redex_samples
                    .iter()
                    .map(|(_, triple)| (leaves(&triple[0]), leaves(&triple[1]), leaves(&triple[2])))
                    .collect(),
            ));
        }
        nested_endpoint_shifts += 1;
    }
    let same_size_trace = trace_signatures
        .windows(2)
        .all(|pair| pair[0].1 == pair[1].1);
    let first_size_mismatches = trace_signatures
        .windows(2)
        .map(|pair| {
            let first = pair[0]
                .1
                .iter()
                .zip(&pair[1].1)
                .position(|(left, right)| left != right);
            match first {
                Some(offset) => format!(
                    "{}:{offset}:{:?}->{:?}",
                    pair[1].0, pair[0].1[offset], pair[1].1[offset]
                ),
                None => format!("{}:identical", pair[1].0),
            }
        })
        .collect::<Vec<_>>();
    let mut non_affine_size_differences = Vec::new();
    for (level, signature) in trace_signatures.iter().skip(1) {
        for (offset, (base, current)) in trace_signatures[0].1.iter().zip(signature).enumerate() {
            for (argument, (base_size, current_size)) in [base.0, base.1, base.2]
                .into_iter()
                .zip([current.0, current.1, current.2])
                .enumerate()
            {
                let difference = current_size as isize - base_size as isize;
                if difference != 0 && difference != (2 * level) as isize {
                    non_affine_size_differences.push(format!(
                        "level={level},offset={offset},arg={argument},delta={difference}"
                    ));
                    if non_affine_size_differences.len() == 8 {
                        break;
                    }
                }
            }
            if non_affine_size_differences.len() == 8 {
                break;
            }
        }
        if non_affine_size_differences.len() == 8 {
            break;
        }
    }
    println!(
        "archive_BP_level_signature\tlevels={:?}\tall_128_redex_size_traces_equal={same_size_trace}\tfirst_pairwise_mismatches={first_size_mismatches:?}\tnon_affine_delta_examples={non_affine_size_differences:?}",
        trace_signatures.iter().map(|(level, _)| *level).collect::<Vec<_>>(),
    );
    println!(
        "archive_nested_endpoint_shift\tcases={nested_endpoint_shifts}\tcomposed_lo_steps=20\tnew_payload=B_P\tregister_occurrences=1"
    );
}

use lemora_pure_s::symbolic::HeadShieldProtection;
use lemora_pure_s::symbolic::{node, SymbolicAlgebra, Template};
use std::collections::{HashMap, HashSet, VecDeque};

const STAGE_MEMO_LIMIT: usize = 100_000;

fn hole_count(t: &Template) -> usize {
    match t {
        Template::S => 0,
        Template::Hole(_) => 1,
        Template::App(l, r) => hole_count(l) + hole_count(r),
    }
}

fn leaf_count(t: &Template) -> usize {
    match t {
        Template::S | Template::Hole(_) => 1,
        Template::App(l, r) => leaf_count(l) + leaf_count(r),
    }
}

fn root_contract(t: &Template) -> Option<Template> {
    let Template::App(left, z) = t else { return None };
    let Template::App(left, y) = left.as_ref() else { return None };
    let Template::App(s, x) = left.as_ref() else { return None };
    if **s != Template::S { return None; }
    Some(node(node(x.as_ref().clone(), z.as_ref().clone()),
              node(y.as_ref().clone(), z.as_ref().clone())))
}

fn is_one_step(source: &Template, target: &Template) -> bool {
    if root_contract(source).as_ref() == Some(target) { return true; }
    match (source, target) {
        (Template::App(sl, sr), Template::App(tl, tr)) =>
            (sr == tr && is_one_step(sl, tl)) ||
            (sl == tl && is_one_step(sr, tr)),
        _ => false,
    }
}

fn successors(t: &Template) -> Vec<Template> {
    let mut out = Vec::new();
    if let Some(root) = root_contract(t) { out.push(root); }
    if let Template::App(l, r) = t {
        out.extend(successors(l).into_iter().map(|u| node(u, r.as_ref().clone())));
        out.extend(successors(r).into_iter().map(|u| node(l.as_ref().clone(), u)));
    }
    out
}

fn root_expansions(t: &Template) -> Vec<Template> {
    let Template::App(left, right) = t else { return Vec::new() };
    let (Template::App(a, z1), Template::App(b, z2)) = (left.as_ref(), right.as_ref()) else {
        return Vec::new();
    };
    if z1 != z2 { return Vec::new(); }
    vec![node(
        node(node(Template::S, a.as_ref().clone()), b.as_ref().clone()),
        z1.as_ref().clone(),
    )]
}

fn one_step_predecessors(t: &Template) -> Vec<Template> {
    let mut out = root_expansions(t);
    if let Template::App(left, right) = t {
        out.extend(
            one_step_predecessors(left)
                .into_iter()
                .map(|u| node(u, right.as_ref().clone())),
        );
        out.extend(
            one_step_predecessors(right)
                .into_iter()
                .map(|u| node(left.as_ref().clone(), u)),
        );
    }
    out
}

fn in_g4(g2: &SymbolicAlgebra, t: &Template) -> bool {
    in_stage_from_g2(g2, t, 2)
}

fn in_g5(g2: &SymbolicAlgebra, t: &Template) -> bool {
    in_stage_from_g2(g2, t, 3)
}

fn in_g6(g2: &SymbolicAlgebra, t: &Template) -> bool {
    in_stage_from_g2(g2, t, 4)
}

fn in_g7(g2: &SymbolicAlgebra, t: &Template) -> bool {
    in_stage_from_g2(g2, t, 5)
}

fn in_g8(g2: &SymbolicAlgebra, t: &Template) -> bool {
    in_stage_from_g2(g2, t, 6)
}

fn in_g9(g2: &SymbolicAlgebra, t: &Template) -> bool {
    in_stage_from_g2(g2, t, 7)
}

fn in_g10(g2: &SymbolicAlgebra, t: &Template) -> bool {
    in_stage_from_g2(g2, t, 8)
}

fn in_g11(g2: &SymbolicAlgebra, t: &Template) -> bool {
    in_stage_from_g2(g2, t, 9)
}

fn in_stage_from_g2(g2: &SymbolicAlgebra, t: &Template, extra_steps: usize) -> bool {
    in_stage_from_g2_cached(g2, t, extra_steps, &mut HashMap::new())
}

type DagId = usize;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum DagNode {
    S,
    Hole(usize),
    App(DagId, DagId),
}

#[derive(Default)]
struct DagArena {
    nodes: Vec<DagNode>,
    intern: HashMap<DagNode, DagId>,
    eval_cache: Vec<Option<usize>>,
}

impl DagArena {
    fn intern(&mut self, node: DagNode) -> DagId {
        if let Some(&id) = self.intern.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node);
        self.eval_cache.push(None);
        self.intern.insert(node, id);
        id
    }

    fn from_template(&mut self, t: &Template) -> DagId {
        match t {
            Template::S => self.intern(DagNode::S),
            Template::Hole(i) => self.intern(DagNode::Hole(*i)),
            Template::App(l, r) => {
                let l = self.from_template(l);
                let r = self.from_template(r);
                self.intern(DagNode::App(l, r))
            }
        }
    }

    fn eval(&mut self, a: &SymbolicAlgebra, id: DagId) -> usize {
        if let Some(q) = self.eval_cache[id] {
            return q;
        }
        let q = match self.nodes[id] {
            DagNode::S => a.algebra.leaf,
            DagNode::Hole(i) => *a.hole_states.get(i).expect("hole state exists"),
            DagNode::App(l, r) => {
                let l = self.eval(a, l);
                let r = self.eval(a, r);
                a.algebra.delta[l][r]
            }
        };
        self.eval_cache[id] = Some(q);
        q
    }

    fn root_contract(&mut self, id: DagId) -> Option<DagId> {
        let DagNode::App(left, z) = self.nodes[id] else { return None };
        let DagNode::App(left, b) = self.nodes[left] else { return None };
        let DagNode::App(s, a) = self.nodes[left] else { return None };
        if self.nodes[s] != DagNode::S {
            return None;
        }
        let az = self.intern(DagNode::App(a, z));
        let bz = self.intern(DagNode::App(b, z));
        Some(self.intern(DagNode::App(az, bz)))
    }

    fn successors(&mut self, id: DagId) -> Vec<DagId> {
        let node = self.nodes[id];
        let mut out = HashSet::new();
        if let Some(root) = self.root_contract(id) {
            out.insert(root);
        }
        if let DagNode::App(l, r) = node {
            for next in self.successors(l) {
                out.insert(self.intern(DagNode::App(next, r)));
            }
            for next in self.successors(r) {
                out.insert(self.intern(DagNode::App(l, next)));
            }
        }
        out.into_iter().collect()
    }

    fn plug_context(&mut self, context: DagId, value: DagId) -> DagId {
        match self.nodes[context] {
            DagNode::S => self.intern(DagNode::S),
            DagNode::Hole(_) => value,
            DagNode::App(left, right) => {
                let left = self.plug_context(left, value);
                let right = self.plug_context(right, value);
                self.intern(DagNode::App(left, right))
            }
        }
    }

    fn to_template(&self, id: DagId) -> Template {
        match self.nodes[id] {
            DagNode::S => Template::S,
            DagNode::Hole(i) => Template::Hole(i),
            DagNode::App(left, right) => {
                node(self.to_template(left), self.to_template(right))
            }
        }
    }
}

/// Exact bounded reachability over hash-consed syntax trees. Node IDs are
/// canonical by structure, so visited-root deduplication is exact while
/// unchanged subtrees are shared across all generated reducts.
fn in_stage_from_g2_bfs(g2: &SymbolicAlgebra, t: &Template, extra_steps: usize) -> bool {
    let mut arena = DagArena::default();
    let start = arena.from_template(t);
    let mut seen = HashSet::from([start]);
    let mut frontier = vec![start];
    for depth in 0..=extra_steps {
        let mut next_frontier = Vec::new();
        for term in frontier {
            if g2.algebra.accept[arena.eval(g2, term)] {
                return true;
            }
            if depth < extra_steps {
                for next in arena.successors(term) {
                    if seen.insert(next) {
                        next_frontier.push(next);
                    }
                }
            }
        }
        frontier = next_frontier;
    }
    false
}

/// Exact positive screen for paths that contract only inside `t`, while
/// testing each contextualized descendant in G2. `None` means the finite
/// root-state budget was reached; `Some(false)` excludes only this restricted
/// path family, since reductions may also occur across the context boundary.
fn in_stage_from_g2_inside_context_bfs(
    g2: &SymbolicAlgebra,
    context: &Template,
    t: &Template,
    extra_steps: usize,
    root_cap: usize,
) -> Option<bool> {
    let mut arena = DagArena::default();
    let context = arena.from_template(context);
    let start = arena.from_template(t);
    let mut seen = HashSet::from([start]);
    let mut frontier = vec![start];
    for depth in 0..=extra_steps {
        let mut next_frontier = Vec::new();
        for term in frontier {
            let contextual = arena.plug_context(context, term);
            if g2.algebra.accept[arena.eval(g2, contextual)] {
                return Some(true);
            }
            if depth < extra_steps {
                for next in arena.successors(term) {
                    if seen.insert(next) {
                        if seen.len() > root_cap {
                            return None;
                        }
                        next_frontier.push(next);
                    }
                }
            }
        }
        frontier = next_frontier;
    }
    Some(false)
}

fn in_stage_from_g2_capped(
    g2: &SymbolicAlgebra,
    t: &Template,
    extra_steps: usize,
    root_cap: usize,
) -> Option<bool> {
    let mut arena = DagArena::default();
    let start = arena.from_template(t);
    let mut seen = HashSet::from([start]);
    let mut frontier = vec![start];
    for depth in 0..=extra_steps {
        let mut next_frontier = Vec::new();
        for term in frontier {
            if g2.algebra.accept[arena.eval(g2, term)] {
                return Some(true);
            }
            if depth < extra_steps {
                for next in arena.successors(term) {
                    if seen.insert(next) {
                        if seen.len() > root_cap {
                            return None;
                        }
                        next_frontier.push(next);
                    }
                }
            }
        }
        frontier = next_frontier;
    }
    Some(false)
}

/// Split finite reachability at the first contraction that is not wholly
/// inside the plugged term. The inner BFS covers every prefix with a fixed
/// context; each boundary successor is then searched freely for the
/// remaining depth. A cap produces None, never a negative answer.
fn in_stage_from_g2_boundary_split(
    g2: &SymbolicAlgebra,
    context: &Template,
    t: &Template,
    extra_steps: usize,
    inner_root_cap: usize,
    suffix_root_cap: usize,
    suffix_query_cap: usize,
) -> (Option<bool>, usize, usize, usize) {
    let mut arena = DagArena::default();
    let context = arena.from_template(context);
    let start = arena.from_template(t);
    let mut seen = HashSet::from([start]);
    let mut frontier = vec![start];
    let mut boundary_edges = 0usize;
    let mut suffix_queries = 0usize;
    let mut unknown_suffix = false;
    for depth in 0..=extra_steps {
        let mut next_frontier = Vec::new();
        for term in frontier {
            let contextual = arena.plug_context(context, term);
            if g2.algebra.accept[arena.eval(g2, contextual)] {
                return (Some(true), seen.len(), boundary_edges, suffix_queries);
            }
            if depth < extra_steps {
                let inner_next = arena.successors(term);
                let inner_contextual: HashSet<_> = inner_next
                    .iter()
                    .map(|&next| arena.plug_context(context, next))
                    .collect();
                for next in arena.successors(contextual) {
                    if !inner_contextual.contains(&next) {
                        boundary_edges += 1;
                        if suffix_queries >= suffix_query_cap {
                            return (None, seen.len(), boundary_edges, suffix_queries);
                        }
                        suffix_queries += 1;
                        let suffix = arena.to_template(next);
                        match in_stage_from_g2_capped(
                            g2,
                            &suffix,
                            extra_steps - depth - 1,
                            suffix_root_cap,
                        ) {
                            Some(true) => {
                                return (Some(true), seen.len(), boundary_edges, suffix_queries)
                            }
                            Some(false) => {}
                            None => unknown_suffix = true,
                        }
                    }
                }
                for next in inner_next {
                    if seen.insert(next) {
                        if seen.len() > inner_root_cap {
                            return (None, seen.len(), boundary_edges, suffix_queries);
                        }
                        next_frontier.push(next);
                    }
                }
            }
        }
        frontier = next_frontier;
    }
    (
        if unknown_suffix { None } else { Some(false) },
        seen.len(),
        boundary_edges,
        suffix_queries,
    )
}

fn in_stage_from_g2_cached(
    g2: &SymbolicAlgebra,
    t: &Template,
    extra_steps: usize,
    memo: &mut HashMap<(Template, usize), bool>,
) -> bool {
    let key = (t.clone(), extra_steps);
    if let Some(&answer) = memo.get(&key) {
        return answer;
    }
    let state = g2.eval(t).expect("term evaluates in G2");
    let answer = g2.algebra.accept[state]
        || (extra_steps > 0
            && successors(t)
                .iter()
                .any(|u| in_stage_from_g2_cached(g2, u, extra_steps - 1, memo)));
    // Bound the cache; an uncached query is still evaluated exactly.
    if memo.len() < STAGE_MEMO_LIMIT {
        memo.insert(key, answer);
    }
    answer
}

fn pure_terms(leaves: usize) -> Vec<Template> {
    if leaves == 1 { return vec![Template::S]; }
    let mut out = Vec::new();
    for left_leaves in 1..leaves {
        for left in pure_terms(left_leaves) {
            for right in pure_terms(leaves - left_leaves) {
                out.push(node(left.clone(), right));
            }
        }
    }
    out
}

fn bounded_contexts(extra_s_leaves: usize) -> Vec<Template> {
    if extra_s_leaves == 0 { return vec![Template::Hole(0)]; }
    let mut out = Vec::new();
    for marked_s_leaves in 0..extra_s_leaves {
        let pure_s_leaves = extra_s_leaves - marked_s_leaves;
        for marked in bounded_contexts(marked_s_leaves) {
            for pure in pure_terms(pure_s_leaves) {
                out.push(node(marked.clone(), pure.clone()));
                out.push(node(pure, marked.clone()));
            }
        }
    }
    out
}

fn plug(context: &Template, value: &Template) -> Template {
    match context {
        Template::S => Template::S,
        Template::Hole(_) => value.clone(),
        Template::App(left, right) => node(plug(left, value), plug(right, value)),
    }
}

/// Lift a concrete rewrite path through a fixed context. If its endpoint
/// remains accepted by G0, this is an exact positive certificate for the
/// contextual term's finite-stage membership (otherwise callers may fall
/// back to exhaustive reachability).
fn context_lifts_path_to_g0(
    g0: &SymbolicAlgebra,
    context: &Template,
    path: &[Template],
) -> bool {
    assert!(!path.is_empty());
    let lifted: Vec<_> = path.iter().map(|term| plug(context, term)).collect();
    for pair in lifted.windows(2) {
        assert!(is_one_step(&pair[0], &pair[1]));
    }
    g0.algebra.accept[g0.eval(lifted.last().unwrap()).unwrap()]
}

fn path_to_accept(a: &SymbolicAlgebra, start: &Template, max_steps: usize) -> Option<Vec<Template>> {
    let mut seen = HashSet::from([start.clone()]);
    let mut queue = VecDeque::from([(start.clone(), vec![start.clone()])]);
    while let Some((t, path)) = queue.pop_front() {
        if a.algebra.accept[a.eval(&t).ok()?] { return Some(path); }
        if path.len() - 1 == max_steps { continue; }
        for u in successors(&t) {
            if seen.insert(u.clone()) {
                let mut next_path = path.clone();
                next_path.push(u.clone());
                queue.push_back((u, next_path));
            }
        }
    }
    None
}

fn insert_pair(
    a: &SymbolicAlgebra,
    pairs: &mut [Vec<Option<(Template, Template)>>],
    source: Template,
    target: Template,
    queue: &mut VecDeque<(usize, usize)>,
) {
    let x = a.eval(&source).expect("source uses the single-hole alphabet");
    let y = a.eval(&target).expect("target uses the single-hole alphabet");
    if pairs[x][y].is_none() {
        pairs[x][y] = Some((source, target));
        queue.push_back((x, y));
    }
}

fn lift_boundary_by_fixed_context(
    g0: &SymbolicAlgebra,
    g2: &SymbolicAlgebra,
    source: Template,
    target: Template,
    left_wrap: bool,
) {
    let mut source = source;
    let mut target = target;
    let mut first_seen = HashMap::new();
    let mut index = 0usize;
    loop {
        assert!(is_one_step(&source, &target));
        let source_state = g2.eval(&source).expect("source evaluates in G2");
        let target_state = g2.eval(&target).expect("target evaluates in G2");
        let pair = (source_state, target_state);
        if let Some(&cycle_start) = first_seen.get(&pair) {
            println!(
                "boundary_context={} pair_cycle_start={} pair_cycle_period={} pair={pair:?} source_G2_accept={} target_G2_accept={}",
                if left_wrap { "S[.]" } else { "[.]S" },
                cycle_start,
                index - cycle_start,
                g2.algebra.accept[source_state],
                g2.algebra.accept[target_state]
            );
            if !g2.algebra.accept[source_state] && g2.algebra.accept[target_state] {
                let path = path_to_accept(g0, &target, 2)
                    .expect("G2 target has a checked path to G0 within two steps");
                assert!(is_one_step(&source, &target));
                println!(
                    "boundary_context={} infinite_B_family=true first_checked_path_to_G0_steps={}",
                    if left_wrap { "S[.]" } else { "[.]S" },
                    path.len() - 1
                );
            } else {
                println!(
                    "boundary_context={} infinite_B_family=false",
                    if left_wrap { "S[.]" } else { "[.]S" }
                );
            }
            break;
        }
        first_seen.insert(pair, index);
        if index > 0 && !g2.algebra.accept[source_state] && g2.algebra.accept[target_state] {
            assert!(is_one_step(&source, &target));
            let path = path_to_accept(g0, &target, 2)
                .expect("G2 target has a checked path to G0 within two steps");
            assert!(path.len() <= 3);
        }
        source = if left_wrap {
            node(Template::S, source)
        } else {
            node(source, Template::S)
        };
        target = if left_wrap {
            node(Template::S, target)
        } else {
            node(target, Template::S)
        };
        index += 1;
    }
}

fn one_hole_crossing_witness(a: &SymbolicAlgebra) -> Option<(Template, Template)> {
    let n = a.algebra.accept.len();
    let mut pure = vec![None; n];
    pure[a.algebra.leaf] = Some(Template::S);
    loop {
        let known = pure.clone();
        let mut changed = false;
        for (i, l) in known.iter().enumerate() {
            let Some(l) = l else { continue };
            for (j, r) in known.iter().enumerate() {
                let Some(r) = r else { continue };
                let q = a.algebra.delta[i][j];
                if pure[q].is_none() {
                    pure[q] = Some(node(l.clone(), r.clone()));
                    changed = true;
                }
            }
        }
        if !changed { break; }
    }

    let mut one = vec![None; n];
    one[a.hole_states[0]] = Some(Template::Hole(0));
    loop {
        let known = one.clone();
        let mut changed = false;
        for (i, h) in known.iter().enumerate() {
            let Some(h) = h else { continue };
            for (j, p) in pure.iter().enumerate() {
                let Some(p) = p else { continue };
                for (q, t) in [
                    (a.algebra.delta[i][j], node(h.clone(), p.clone())),
                    (a.algebra.delta[j][i], node(p.clone(), h.clone())),
                ] {
                    if one[q].is_none() {
                        one[q] = Some(t);
                        changed = true;
                    }
                }
            }
        }
        if !changed { break; }
    }

    let mut args = Vec::new();
    args.extend(pure.iter().filter_map(|t| t.clone().map(|t| (0, t))));
    args.extend(one.iter().filter_map(|t| t.clone().map(|t| (1, t))));
    let mut pairs = vec![vec![None; n]; n];
    let mut queue = VecDeque::new();

    for (hx, tx) in &args {
        for (hy, ty) in &args {
            for (hz, tz) in &args {
                if hx + hy + hz != 1 { continue; }
                let source = node(node(node(Template::S, tx.clone()), ty.clone()), tz.clone());
                let target = node(node(tx.clone(), tz.clone()), node(ty.clone(), tz.clone()));
                insert_pair(a, &mut pairs, source, target, &mut queue);
            }
        }
    }

    while let Some((x, y)) = queue.pop_front() {
        let (source, target) = pairs[x][y].as_ref().expect("queued pair has witness").clone();
        if !a.algebra.accept[x] && a.algebra.accept[y] { return Some((source, target)); }
        for sibling in pure.iter().filter_map(Option::as_ref) {
            insert_pair(a, &mut pairs, node(source.clone(), sibling.clone()), node(target.clone(), sibling.clone()), &mut queue);
            insert_pair(a, &mut pairs, node(sibling.clone(), source.clone()), node(sibling.clone(), target.clone()), &mut queue);
        }
    }
    None
}

fn main() {
    let cap = 20_000;
    let quick_stage_witnesses = std::env::args().any(|arg| arg == "--quick-stage-witnesses");
    let shield = HeadShieldProtection::new().expect("construct fixed G algebra");
    let initial = shield
        .materialize(1, 300)
        .expect("materialize fixed G algebra")
        .expect("initial materialization fits cap")
        .quotient()
        .expect("minimize initial algebra");

    let g0 = initial.clone();
    let mut current = initial;
    println!(
        "G0_states={} G0_hole_states={:?}",
        current.algebra.accept.len(), current.hole_states
    );

    for stage in 1..=4 {
        let stage_cap = if quick_stage_witnesses && stage == 3 { 1 } else { cap };
        let crossings = current
            .backward_crossings()
            .expect("exact contextual relation");
        match current.preimage(true, stage_cap).expect("exact preimage") {
            None => {
                println!("G{stage}_closure=cap:{stage_cap} previous_crossings={crossings}");
                match current.compressed_reflexive_preimage(stage_cap).expect("compressed exact preimage") {
                    Some(compressed) => {
                        let summaries = compressed.algebra.accept.len();
                        let minimized = compressed.quotient().expect("minimize compressed preimage");
                        println!("G{stage}_compressed_summaries={summaries} G{stage}_compressed_minimum_states={} G{stage}_compressed_backward_crossings={}",
                            minimized.algebra.accept.len(),
                            minimized.backward_crossings().expect("exact contextual relation"));
                    }
                    None => println!("G{stage}_compressed_closure=cap:{stage_cap}"),
                }
                if let Some((source, target)) = one_hole_crossing_witness(&current) {
                    assert_eq!(hole_count(&source), 1);
                    assert!(is_one_step(&source, &target));
                    assert!(!current.algebra.accept[current.eval(&source).unwrap()]);
                    assert!(current.algebra.accept[current.eval(&target).unwrap()]);
                    let path = path_to_accept(&g0, &target, 2)
                        .expect("a G2 member has a path of at most two steps to G0");
                    assert!(path.len() <= 3);
                    println!("one_hole_G{stage}_target_to_G0_steps={}", path.len() - 1);
                    println!("one_hole_G{stage}_witness_leaves={} source={source:?} target={target:?}", leaf_count(&source));
                    let mut exact_g4_witnesses = HashSet::new();
                    for predecessor in one_step_predecessors(&source) {
                        assert!(is_one_step(&predecessor, &source));
                        if current.algebra.accept[current.eval(&predecessor).unwrap()] {
                            continue;
                        }
                        let immediate_states: Vec<_> = successors(&predecessor)
                            .into_iter()
                            .map(|u| current.eval(&u).unwrap())
                            .collect();
                        if immediate_states
                            .iter()
                            .any(|&q| current.algebra.accept[q])
                        {
                            continue;
                        }
                        exact_g4_witnesses.insert(predecessor);
                    }
                    for predecessor in &exact_g4_witnesses {
                        assert_eq!(hole_count(predecessor), 1);
                        let path = path_to_accept(&g0, predecessor, 4)
                            .expect("the lifted G3 witness reaches G0 within four steps");
                        assert_eq!(path.len() - 1, 4);
                        println!(
                            "one_hole_G4_not_G3_witness_leaves={} predecessor={predecessor:?} shortest_G0_path_steps={} source_G2_rejects=true every_direct_successor_G2_rejects=true",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G4_not_G3_witness_count={}",
                        exact_g4_witnesses.len()
                    );
                    let mut exact_g5_witnesses = HashSet::new();
                    for g4_term in &exact_g4_witnesses {
                        assert!(in_g4(&current, g4_term));
                        for predecessor in one_step_predecessors(g4_term) {
                            assert!(is_one_step(&predecessor, g4_term));
                            if in_g4(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 5)
                                .expect("G4 predecessor reaches G0 within five steps");
                            assert_eq!(path.len() - 1, 5);
                            exact_g5_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &exact_g5_witnesses {
                        let path = path_to_accept(&g0, predecessor, 5)
                            .expect("G5 witness reaches G0 within five steps");
                        println!(
                            "one_hole_G5_not_G4_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G5_not_G4_witness_count={}",
                        exact_g5_witnesses.len()
                    );
                    let mut exact_g6_witnesses = HashSet::new();
                    for g5_term in &exact_g5_witnesses {
                        assert!(in_g5(&current, g5_term));
                        for predecessor in one_step_predecessors(g5_term) {
                            assert!(is_one_step(&predecessor, g5_term));
                            if in_g5(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 6)
                                .expect("G5 predecessor reaches G0 within six steps");
                            assert_eq!(path.len() - 1, 6);
                            exact_g6_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &exact_g6_witnesses {
                        let path = path_to_accept(&g0, predecessor, 6)
                            .expect("G6 witness reaches G0 within six steps");
                        println!(
                            "one_hole_G6_not_G5_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G6_not_G5_witness_count={}",
                        exact_g6_witnesses.len()
                    );
                    let mut exact_g7_witnesses = HashSet::new();
                    for g6_term in &exact_g6_witnesses {
                        assert!(in_g6(&current, g6_term));
                        for predecessor in one_step_predecessors(g6_term) {
                            assert!(is_one_step(&predecessor, g6_term));
                            if in_g6(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 7)
                                .expect("G6 predecessor reaches G0 within seven steps");
                            assert_eq!(path.len() - 1, 7);
                            exact_g7_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &exact_g7_witnesses {
                        let path = path_to_accept(&g0, predecessor, 7)
                            .expect("G7 witness reaches G0 within seven steps");
                        println!(
                            "one_hole_G7_not_G6_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G7_not_G6_witness_count={}",
                        exact_g7_witnesses.len()
                    );
                    let small_contexts: HashSet<_> = (1..=9)
                        .flat_map(bounded_contexts)
                        .collect();
                    let mut contextual_g6_targets = HashSet::new();
                    for g6_term in &exact_g6_witnesses {
                        contextual_g6_targets.insert(g6_term.clone());
                        for context in &small_contexts {
                            let contextual = plug(context, g6_term);
                            if in_g6(&current, &contextual) {
                                contextual_g6_targets.insert(contextual);
                            }
                        }
                    }
                    let mut contextual_g7_witnesses = HashSet::new();
                    for g6_term in &contextual_g6_targets {
                        for predecessor in one_step_predecessors(g6_term) {
                            assert!(is_one_step(&predecessor, g6_term));
                            if in_g6(&current, &predecessor) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 7)
                                .expect("contextual G6 predecessor reaches G0 within seven steps");
                            assert_eq!(path.len() - 1, 7);
                            contextual_g7_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &contextual_g7_witnesses {
                        let path = path_to_accept(&g0, predecessor, 7)
                            .expect("contextual G7 witness reaches G0 within seven steps");
                        println!(
                            "contextual_one_hole_G7_not_G6_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G6_context_targets_with_1_to_9_S_leaves={} contextual_G7_not_G6_witness_count={}",
                        contextual_g6_targets.len(),
                        contextual_g7_witnesses.len()
                    );
                    let mut exact_g8_witnesses = HashSet::new();
                    for g7_term in &contextual_g7_witnesses {
                        assert!(in_g7(&current, g7_term));
                        for predecessor in one_step_predecessors(g7_term) {
                            assert!(is_one_step(&predecessor, g7_term));
                            if in_g7(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 8)
                                .expect("G7 predecessor reaches G0 within eight steps");
                            assert_eq!(path.len() - 1, 8);
                            exact_g8_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &exact_g8_witnesses {
                        let path = path_to_accept(&g0, predecessor, 8)
                            .expect("G8 witness reaches G0 within eight steps");
                        println!(
                            "contextual_one_hole_G8_not_G7_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "contextual_one_hole_G8_not_G7_witness_count={}",
                        exact_g8_witnesses.len()
                    );
                    let mut exact_g9_witnesses = HashSet::new();
                    for g8_term in &exact_g8_witnesses {
                        assert!(in_g8(&current, g8_term));
                        for predecessor in one_step_predecessors(g8_term) {
                            assert!(is_one_step(&predecessor, g8_term));
                            if in_g8(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 9)
                                .expect("G8 predecessor reaches G0 within nine steps");
                            assert_eq!(path.len() - 1, 9);
                            exact_g9_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &exact_g9_witnesses {
                        let path = path_to_accept(&g0, predecessor, 9)
                            .expect("G9 witness reaches G0 within nine steps");
                        println!(
                            "contextual_one_hole_G9_not_G8_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "contextual_one_hole_G9_not_G8_witness_count={}",
                        exact_g9_witnesses.len()
                    );
                    let mut wrapped_g8_targets = exact_g8_witnesses.clone();
                    for g8_term in &exact_g8_witnesses {
                        for left_wrap in [true, false] {
                            let mut wrapped = g8_term.clone();
                            for _ in 0..10 {
                                wrapped = if left_wrap {
                                    node(Template::S, wrapped)
                                } else {
                                    node(wrapped, Template::S)
                                };
                                if in_g8(&current, &wrapped) {
                                    wrapped_g8_targets.insert(wrapped.clone());
                                }
                            }
                        }
                    }
                    let mut unary_context_g9_witnesses = HashSet::new();
                    for g8_term in &wrapped_g8_targets {
                        for predecessor in one_step_predecessors(g8_term) {
                            assert!(is_one_step(&predecessor, g8_term));
                            if in_g8(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 9)
                                .expect("unary-context G8 predecessor reaches G0 within nine steps");
                            assert_eq!(path.len() - 1, 9);
                            unary_context_g9_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &unary_context_g9_witnesses {
                        let path = path_to_accept(&g0, predecessor, 9)
                            .expect("unary-context G9 witness reaches G0 within nine steps");
                        println!(
                            "unary_context_one_hole_G9_not_G8_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G8_targets_under_1_to_10_left_or_right_S_wrappers={} unary_context_G9_not_G8_witness_count={}",
                        wrapped_g8_targets.len(),
                        unary_context_g9_witnesses.len()
                    );
                    let medium_contexts: HashSet<_> = (1..=5)
                        .flat_map(bounded_contexts)
                        .collect();
                    let mut contextual_g8_targets = exact_g8_witnesses.clone();
                    for g8_term in &exact_g8_witnesses {
                        for context in &medium_contexts {
                            let contextual = plug(context, g8_term);
                            if in_g8(&current, &contextual) {
                                contextual_g8_targets.insert(contextual);
                            }
                        }
                    }
                    let mut medium_context_g9_witnesses = HashSet::new();
                    for g8_term in &contextual_g8_targets {
                        for predecessor in one_step_predecessors(g8_term) {
                            assert!(is_one_step(&predecessor, g8_term));
                            if in_g8(&current, &predecessor) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 9)
                                .expect("bounded-context G8 predecessor reaches G0 within nine steps");
                            assert_eq!(path.len() - 1, 9);
                            medium_context_g9_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &medium_context_g9_witnesses {
                        let path = path_to_accept(&g0, predecessor, 9)
                            .expect("bounded-context G9 witness reaches G0 within nine steps");
                        println!(
                            "bounded_context_one_hole_G9_not_G8_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G8_context_targets_with_1_to_5_S_leaves={} bounded_context_G9_not_G8_witness_count={}",
                        contextual_g8_targets.len(),
                        medium_context_g9_witnesses.len()
                    );
                    let mut exact_g10_witnesses = HashSet::new();
                    for g9_term in &medium_context_g9_witnesses {
                        assert!(in_g9(&current, g9_term));
                        for predecessor in one_step_predecessors(g9_term) {
                            assert!(is_one_step(&predecessor, g9_term));
                            if in_g9(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 10)
                                .expect("G9 predecessor reaches G0 within ten steps");
                            assert_eq!(path.len() - 1, 10);
                            exact_g10_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &exact_g10_witnesses {
                        let path = path_to_accept(&g0, predecessor, 10)
                            .expect("G10 witness reaches G0 within ten steps");
                        println!(
                            "contextual_one_hole_G10_not_G9_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "contextual_one_hole_G10_not_G9_witness_count={}",
                        exact_g10_witnesses.len()
                    );
                    let mut exact_g11_witnesses = HashSet::new();
                    for g10_term in &exact_g10_witnesses {
                        assert!(in_g10(&current, g10_term));
                        for predecessor in one_step_predecessors(g10_term) {
                            assert!(is_one_step(&predecessor, g10_term));
                            if in_g10(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 11)
                                .expect("G10 predecessor reaches G0 within eleven steps");
                            assert_eq!(path.len() - 1, 11);
                            exact_g11_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &exact_g11_witnesses {
                        let path = path_to_accept(&g0, predecessor, 11)
                            .expect("G11 witness reaches G0 within eleven steps");
                        println!(
                            "one_hole_G11_not_G10_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G11_not_G10_witness_count={}",
                        exact_g11_witnesses.len()
                    );
                    let mut exact_g12_witnesses = HashSet::new();
                    for g11_term in &exact_g11_witnesses {
                        assert!(in_g11(&current, g11_term));
                        for predecessor in one_step_predecessors(g11_term) {
                            assert!(is_one_step(&predecessor, g11_term));
                            if in_g11(&current, &predecessor) {
                                continue;
                            }
                            assert_eq!(hole_count(&predecessor), 1);
                            let path = path_to_accept(&g0, &predecessor, 12)
                                .expect("G11 predecessor reaches G0 within twelve steps");
                            assert_eq!(path.len() - 1, 12);
                            exact_g12_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &exact_g12_witnesses {
                        let path = path_to_accept(&g0, predecessor, 12)
                            .expect("G12 witness reaches G0 within twelve steps");
                        println!(
                            "one_hole_G12_not_G11_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G12_not_G11_witness_count={}",
                        exact_g12_witnesses.len()
                    );
                    let tiny_contexts: HashSet<_> = (1..=2)
                        .flat_map(bounded_contexts)
                        .collect();
                    let mut contextual_g11_targets = exact_g11_witnesses.clone();
                    let mut stage_memo = HashMap::new();
                    for g11_term in &exact_g11_witnesses {
                        for context in &tiny_contexts {
                            let contextual = plug(context, g11_term);
                            if in_stage_from_g2_cached(&current, &contextual, 9, &mut stage_memo) {
                                contextual_g11_targets.insert(contextual);
                            }
                        }
                    }
                    let mut contextual_g12_witnesses = HashSet::new();
                    for g11_term in &contextual_g11_targets {
                        for predecessor in one_step_predecessors(g11_term) {
                            assert!(is_one_step(&predecessor, g11_term));
                            if in_stage_from_g2_cached(&current, &predecessor, 9, &mut stage_memo) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 12)
                                .expect("contextual G11 predecessor reaches G0 within twelve steps");
                            assert_eq!(path.len() - 1, 12);
                            contextual_g12_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &contextual_g12_witnesses {
                        let path = path_to_accept(&g0, predecessor, 12)
                            .expect("contextual G12 witness reaches G0 within twelve steps");
                        println!(
                            "contextual_one_hole_G12_not_G11_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G11_context_targets_with_1_to_2_S_leaves={} contextual_G12_not_G11_witness_count={} memo_entries={}",
                        contextual_g11_targets.len(),
                        contextual_g12_witnesses.len(),
                        stage_memo.len()
                    );
                    let mut direct_g13_witnesses = HashSet::new();
                    for g12_term in &contextual_g12_witnesses {
                        assert!(in_stage_from_g2_cached(&current, g12_term, 10, &mut stage_memo));
                        for predecessor in one_step_predecessors(g12_term) {
                            assert!(is_one_step(&predecessor, g12_term));
                            if in_stage_from_g2_cached(&current, &predecessor, 10, &mut stage_memo) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 13)
                                .expect("G12 predecessor reaches G0 within thirteen steps");
                            assert_eq!(path.len() - 1, 13);
                            direct_g13_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &direct_g13_witnesses {
                        let path = path_to_accept(&g0, predecessor, 13)
                            .expect("G13 witness reaches G0 within thirteen steps");
                        println!(
                            "direct_one_hole_G13_not_G12_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "direct_one_hole_G13_not_G12_witness_count={}",
                        direct_g13_witnesses.len()
                    );
                    let mut direct_g14_witnesses = HashSet::new();
                    for g13_term in &direct_g13_witnesses {
                        assert!(in_stage_from_g2_cached(&current, g13_term, 11, &mut stage_memo));
                        for predecessor in one_step_predecessors(g13_term) {
                            assert!(is_one_step(&predecessor, g13_term));
                            if in_stage_from_g2_cached(&current, &predecessor, 11, &mut stage_memo) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 14)
                                .expect("G13 predecessor reaches G0 within fourteen steps");
                            assert_eq!(path.len() - 1, 14);
                            direct_g14_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &direct_g14_witnesses {
                        let path = path_to_accept(&g0, predecessor, 14)
                            .expect("G14 witness reaches G0 within fourteen steps");
                        println!(
                            "direct_one_hole_G14_not_G13_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "direct_one_hole_G14_not_G13_witness_count={}",
                        direct_g14_witnesses.len()
                    );
                    let mut direct_g15_witnesses = HashSet::new();
                    for g14_term in &direct_g14_witnesses {
                        assert!(in_stage_from_g2_cached(&current, g14_term, 12, &mut stage_memo));
                        for predecessor in one_step_predecessors(g14_term) {
                            assert!(is_one_step(&predecessor, g14_term));
                            if in_stage_from_g2_cached(&current, &predecessor, 12, &mut stage_memo) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 15)
                                .expect("G14 predecessor reaches G0 within fifteen steps");
                            assert_eq!(path.len() - 1, 15);
                            direct_g15_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &direct_g15_witnesses {
                        let path = path_to_accept(&g0, predecessor, 15)
                            .expect("G15 witness reaches G0 within fifteen steps");
                        println!(
                            "direct_one_hole_G15_not_G14_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "direct_one_hole_G15_not_G14_witness_count={}",
                        direct_g15_witnesses.len()
                    );
                    let mut contextual_g14_targets = direct_g14_witnesses.clone();
                    let max_context_leaves = if std::env::args().any(|arg| arg == "--context-up-to-2") {
                        2
                    } else {
                        1
                    };
                    for g14_term in &direct_g14_witnesses {
                        for added_s_leaves in 1..=max_context_leaves {
                            for context in bounded_contexts(added_s_leaves) {
                                let contextual = plug(&context, g14_term);
                                if in_stage_from_g2_bfs(&current, &contextual, 12) {
                                    contextual_g14_targets.insert(contextual);
                                }
                            }
                        }
                    }
                    let mut contextual_g15_witnesses = HashSet::new();
                    for g14_term in &contextual_g14_targets {
                        for predecessor in one_step_predecessors(g14_term) {
                            assert!(is_one_step(&predecessor, g14_term));
                            assert_eq!(hole_count(&predecessor), 1);
                            if in_stage_from_g2_bfs(&current, &predecessor, 12) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 15)
                                .expect("contextual G14 predecessor reaches G0 within fifteen steps");
                            assert_eq!(path.len() - 1, 15);
                            contextual_g15_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &contextual_g15_witnesses {
                        let path = path_to_accept(&g0, predecessor, 15)
                            .expect("contextual G15 witness reaches G0 within fifteen steps");
                        println!(
                            "contextual_one_hole_G15_not_G14_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G14_context_targets_with_1_to_{}_S_leaves={} contextual_G15_not_G14_witness_count={}",
                        max_context_leaves,
                        contextual_g14_targets.len(),
                        contextual_g15_witnesses.len()
                    );
                    let mut direct_g16_witnesses = HashSet::new();
                    for g15_term in &contextual_g15_witnesses {
                        for predecessor in one_step_predecessors(g15_term) {
                            assert!(is_one_step(&predecessor, g15_term));
                            assert_eq!(hole_count(&predecessor), 1);
                            if in_stage_from_g2_bfs(&current, &predecessor, 13) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 16)
                                .expect("G15 predecessor reaches G0 within sixteen steps");
                            assert_eq!(path.len() - 1, 16);
                            direct_g16_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &direct_g16_witnesses {
                        let path = path_to_accept(&g0, predecessor, 16)
                            .expect("G16 witness reaches G0 within sixteen steps");
                        println!(
                            "direct_one_hole_G16_not_G15_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "direct_one_hole_G16_not_G15_witness_count={}",
                        direct_g16_witnesses.len()
                    );
                    let mut direct_g17_witnesses = HashSet::new();
                    for g16_term in &direct_g16_witnesses {
                        for predecessor in one_step_predecessors(g16_term) {
                            assert!(is_one_step(&predecessor, g16_term));
                            assert_eq!(hole_count(&predecessor), 1);
                            if in_stage_from_g2_bfs(&current, &predecessor, 14) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 17)
                                .expect("G16 predecessor reaches G0 within seventeen steps");
                            assert_eq!(path.len() - 1, 17);
                            direct_g17_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &direct_g17_witnesses {
                        let path = path_to_accept(&g0, predecessor, 17)
                            .expect("G17 witness reaches G0 within seventeen steps");
                        println!(
                            "direct_one_hole_G17_not_G16_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "direct_one_hole_G17_not_G16_witness_count={}",
                        direct_g17_witnesses.len()
                    );
                    let mut direct_g18_witnesses = HashSet::new();
                    for g17_term in &direct_g17_witnesses {
                        for predecessor in one_step_predecessors(g17_term) {
                            assert!(is_one_step(&predecessor, g17_term));
                            assert_eq!(hole_count(&predecessor), 1);
                            if in_stage_from_g2_bfs(&current, &predecessor, 15) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 18)
                                .expect("G17 predecessor reaches G0 within eighteen steps");
                            assert_eq!(path.len() - 1, 18);
                            direct_g18_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &direct_g18_witnesses {
                        let path = path_to_accept(&g0, predecessor, 18)
                            .expect("G18 witness reaches G0 within eighteen steps");
                        println!(
                            "direct_one_hole_G18_not_G17_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "direct_one_hole_G18_not_G17_witness_count={}",
                        direct_g18_witnesses.len()
                    );
                    let mut contextual_g17_targets = direct_g17_witnesses.clone();
                    let max_g17_context_leaves = if std::env::args().any(|arg| arg == "--g17-context-up-to-2") {
                        2
                    } else {
                        1
                    };
                    let lifted_context_only =
                        std::env::args().any(|arg| arg == "--g17-lifted-context-only");
                    let inner_path_screen =
                        std::env::args().any(|arg| arg == "--g17-inner-path-screen");
                    let boundary_split_screen =
                        std::env::args().any(|arg| arg == "--g17-boundary-split-screen");
                    let boundary_split_expand =
                        std::env::args().any(|arg| arg == "--g17-boundary-split-expand");
                    let inner_root_cap = std::env::args()
                        .find_map(|arg| {
                            arg.strip_prefix("--g17-inner-root-cap=")
                                .and_then(|value| value.parse::<usize>().ok())
                        })
                        .unwrap_or(100_000);
                    let boundary_query_cap = std::env::args()
                        .find_map(|arg| {
                            arg.strip_prefix("--g17-boundary-query-cap=")
                                .and_then(|value| value.parse::<usize>().ok())
                        })
                        .unwrap_or(100);
                    let mut lifted_context_count = 0usize;
                    let mut lifted_context_counts_by_size = [0usize; 3];
                    let mut fallback_context_count = 0usize;
                    for g17_term in &direct_g17_witnesses {
                        let path = path_to_accept(&g0, g17_term, 17)
                            .expect("G17 context seed reaches G0 within seventeen steps");
                        assert_eq!(path.len() - 1, 17);
                        for added_s_leaves in 1..=max_g17_context_leaves {
                            for context in bounded_contexts(added_s_leaves) {
                                let contextual = plug(&context, g17_term);
                                let lifted_path_works =
                                    context_lifts_path_to_g0(&g0, &context, &path);
                                if lifted_path_works {
                                    lifted_context_count += 1;
                                    lifted_context_counts_by_size[added_s_leaves] += 1;
                                    if lifted_context_only {
                                        println!(
                                            "g17_context_lifted_path leaf_count={added_s_leaves} context={context:?}"
                                        );
                                    }
                                    contextual_g17_targets.insert(contextual);
                                } else if boundary_split_screen && added_s_leaves == 2 {
                                    let (result, inner_roots, boundary_edges, suffix_queries) =
                                        in_stage_from_g2_boundary_split(
                                            &current,
                                            &context,
                                            g17_term,
                                            15,
                                            inner_root_cap,
                                            100_000,
                                            boundary_query_cap,
                                        );
                                    println!(
                                        "g17_context_boundary_split leaf_count={added_s_leaves} context={context:?} result={result:?} inner_roots={inner_roots} boundary_edges={boundary_edges} suffix_queries={suffix_queries}"
                                    );
                                    if boundary_split_expand && result.is_none() {
                                        panic!("refusing stage expansion from an incomplete G17 context screen");
                                    }
                                    if result == Some(true) {
                                        contextual_g17_targets.insert(contextual);
                                    }
                                } else if boundary_split_screen {
                                    println!(
                                        "g17_context_boundary_split leaf_count={added_s_leaves} context={context:?} result=skipped"
                                    );
                                } else if inner_path_screen && added_s_leaves == 2 {
                                    let result = in_stage_from_g2_inside_context_bfs(
                                        &current,
                                        &context,
                                        g17_term,
                                        15,
                                        inner_root_cap,
                                    );
                                    println!(
                                        "g17_context_inner_path_screen leaf_count={added_s_leaves} context={context:?} result={result:?}"
                                    );
                                    if result == Some(true) {
                                        contextual_g17_targets.insert(contextual);
                                    }
                                } else if inner_path_screen {
                                    println!(
                                        "g17_context_inner_path_screen leaf_count={added_s_leaves} context={context:?} result=skipped"
                                    );
                                } else if !lifted_context_only {
                                    fallback_context_count += 1;
                                    if in_stage_from_g2_bfs(&current, &contextual, 15) {
                                        contextual_g17_targets.insert(contextual);
                                    }
                                } else {
                                    println!(
                                        "g17_context_single_path_miss leaf_count={added_s_leaves} context={context:?}"
                                    );
                                }
                            }
                        }
                    }
                    println!(
                        "one_hole_G17_context_targets={} lifted_path_certificates={} lifted_1S={} lifted_2S={} exact_fallback_queries={}",
                        contextual_g17_targets.len(),
                        lifted_context_count,
                        lifted_context_counts_by_size[1],
                        lifted_context_counts_by_size[2],
                        fallback_context_count
                    );
                    if boundary_split_expand {
                        assert_eq!(contextual_g17_targets.len(), 5);
                    }
                    if lifted_context_only {
                        println!("g17_lifted_context_screen_only=true");
                        return;
                    }
                    if inner_path_screen {
                        println!("g17_inner_path_screen_only=true");
                        return;
                    }
                    if boundary_split_screen && !boundary_split_expand {
                        println!("g17_boundary_split_screen_only=true");
                        return;
                    }
                    let mut contextual_g18_witnesses = HashSet::new();
                    for g17_term in &contextual_g17_targets {
                        for predecessor in one_step_predecessors(g17_term) {
                            assert!(is_one_step(&predecessor, g17_term));
                            assert_eq!(hole_count(&predecessor), 1);
                            if in_stage_from_g2_bfs(&current, &predecessor, 15) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 18)
                                .expect("contextual G17 predecessor reaches G0 within eighteen steps");
                            assert_eq!(path.len() - 1, 18);
                            contextual_g18_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &contextual_g18_witnesses {
                        let path = path_to_accept(&g0, predecessor, 18)
                            .expect("contextual G18 witness reaches G0 within eighteen steps");
                        println!(
                            "contextual_one_hole_G18_not_G17_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "one_hole_G17_context_targets_with_1_to_{}_S_leaves={} contextual_G18_not_G17_witness_count={}",
                        max_g17_context_leaves,
                        contextual_g17_targets.len(),
                        contextual_g18_witnesses.len()
                    );
                    let mut direct_g19_witnesses = HashSet::new();
                    for g18_term in &contextual_g18_witnesses {
                        for predecessor in one_step_predecessors(g18_term) {
                            assert!(is_one_step(&predecessor, g18_term));
                            assert_eq!(hole_count(&predecessor), 1);
                            if in_stage_from_g2_bfs(&current, &predecessor, 16) {
                                continue;
                            }
                            let path = path_to_accept(&g0, &predecessor, 19)
                                .expect("G18 predecessor reaches G0 within nineteen steps");
                            assert_eq!(path.len() - 1, 19);
                            direct_g19_witnesses.insert(predecessor);
                        }
                    }
                    for predecessor in &direct_g19_witnesses {
                        let path = path_to_accept(&g0, predecessor, 19)
                            .expect("G19 witness reaches G0 within nineteen steps");
                        println!(
                            "direct_one_hole_G19_not_G18_witness_leaves={} shortest_G0_path_steps={} predecessor={predecessor:?}",
                            leaf_count(predecessor),
                            path.len() - 1
                        );
                    }
                    println!(
                        "direct_one_hole_G19_not_G18_witness_count={}",
                        direct_g19_witnesses.len()
                    );
                    lift_boundary_by_fixed_context(&g0, &current, source.clone(), target.clone(), true);
                    lift_boundary_by_fixed_context(&g0, &current, source, target, false);
                } else {
                    println!("one_hole_G{stage}_witness=none_in_exact_context_pair_closure");
                }
                break;
            }
            Some(raw) => {
                let raw_states = raw.algebra.accept.len();
                let raw_accepting = raw.algebra.accept.iter().filter(|&&x| x).count();
                let minimized = raw.quotient().expect("minimize exact preimage");
                println!(
                    "G{stage}_raw_states={raw_states} G{stage}_raw_accepting={raw_accepting} G{stage}_minimum_states={} G{stage}_backward_crossings={} G{stage}_hole_states={:?}",
                    minimized.algebra.accept.len(),
                    minimized.backward_crossings().expect("exact contextual relation"),
                    minimized.hole_states
                );
                current = minimized;
            }
        }
    }
}

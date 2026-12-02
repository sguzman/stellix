//! Hash-consed strict-LO search for branch-specific continuations of the
//! exact tower selector. DAG sharing is representational only: an LO step
//! rebuilds the path to the selected occurrence and leaves other occurrences
//! unchanged.
use std::collections::HashMap;

type Id = usize;

#[derive(Clone)]
enum Control {
    S,
    App(Box<Control>, Box<Control>),
}

fn control_trees(leaves: usize) -> Vec<Control> {
    if leaves == 1 {
        return vec![Control::S];
    }
    let mut result = Vec::new();
    for left_size in 1..leaves {
        for left in control_trees(left_size) {
            for right in control_trees(leaves - left_size) {
                result.push(Control::App(Box::new(left.clone()), Box::new(right)));
            }
        }
    }
    result
}

fn controls(max_leaves: usize) -> Vec<Control> {
    (1..=max_leaves).flat_map(control_trees).collect()
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Node {
    S,
    App(Id, Id),
}

struct Arena {
    nodes: Vec<Node>,
    ids: HashMap<Node, Id>,
    leaves: Vec<usize>,
    lo_successor: Vec<Option<Option<Id>>>,
}

impl Arena {
    fn new() -> Self {
        Self {
            nodes: vec![Node::S],
            ids: HashMap::from([(Node::S, 0)]),
            leaves: vec![1],
            lo_successor: vec![None],
        }
    }

    fn intern(&mut self, node: Node) -> Result<Id, &'static str> {
        if let Some(&id) = self.ids.get(&node) {
            return Ok(id);
        }
        const NODE_CAP: usize = 2_000_000;
        if self.nodes.len() >= NODE_CAP {
            return Err("node-cap");
        }
        let leaf_count = match node {
            Node::S => 1,
            Node::App(left, right) => self.leaves[left].saturating_add(self.leaves[right]),
        };
        let id = self.nodes.len();
        self.nodes.push(node);
        self.ids.insert(node, id);
        self.leaves.push(leaf_count);
        self.lo_successor.push(None);
        Ok(id)
    }

    fn app(&mut self, left: Id, right: Id) -> Result<Id, &'static str> {
        self.intern(Node::App(left, right))
    }

    fn tower(&mut self, n: usize) -> Result<Id, &'static str> {
        let s = 0;
        let b = self.app(s, s)?;
        let a_left = self.app(s, b)?;
        let mut tower = self.app(a_left, b)?;
        for _ in 0..n {
            tower = self.app(b, tower)?;
        }
        Ok(tower)
    }

    fn import_control(&mut self, control: &Control) -> Result<Id, &'static str> {
        match control {
            Control::S => Ok(0),
            Control::App(left, right) => {
                let left = self.import_control(left)?;
                let right = self.import_control(right)?;
                self.app(left, right)
            }
        }
    }

    fn root_args(&self, id: Id) -> Option<(Id, Id, Id)> {
        let Node::App(xy, z) = self.nodes[id] else {
            return None;
        };
        let Node::App(sx, y) = self.nodes[xy] else {
            return None;
        };
        let Node::App(s, x) = self.nodes[sx] else {
            return None;
        };
        (self.nodes[s] == Node::S).then_some((x, y, z))
    }

    fn root_contract(&mut self, id: Id) -> Result<Option<Id>, &'static str> {
        let Some((x, y, z)) = self.root_args(id) else {
            return Ok(None);
        };
        let left = self.app(x, z)?;
        let right = self.app(y, z)?;
        Ok(Some(self.app(left, right)?))
    }

    fn lo_step(&mut self, id: Id) -> Result<Option<Id>, &'static str> {
        if let Some(cached) = self.lo_successor[id] {
            return Ok(cached);
        }
        let result = if let Some(root) = self.root_contract(id)? {
            Some(root)
        } else if let Node::App(left, right) = self.nodes[id] {
            if let Some(next_left) = self.lo_step(left)? {
                Some(self.app(next_left, right)?)
            } else if let Some(next_right) = self.lo_step(right)? {
                Some(self.app(left, next_right)?)
            } else {
                None
            }
        } else {
            None
        };
        self.lo_successor[id] = Some(result);
        Ok(result)
    }

    fn spine(&self, mut id: Id) -> (Id, Vec<Id>) {
        let mut args = Vec::new();
        while let Node::App(left, right) = self.nodes[id] {
            args.push(right);
            id = left;
        }
        args.reverse();
        (id, args)
    }

    fn dispatch(&self, id: Id) -> Option<(Id, Id, Id)> {
        let (head, args) = self.spine(id);
        if self.nodes[head] != Node::S || args.len() != 3 {
            return None;
        }
        Some((args[0], args[1], args[2]))
    }

    fn show(&self, id: Id) -> String {
        match self.nodes[id] {
            Node::S => "S".to_owned(),
            Node::App(left, right) => format!("({} {})", self.show(left), self.show(right)),
        }
    }

    #[cfg(test)]
    fn materialize(&self, id: Id) -> Tree {
        match self.nodes[id] {
            Node::S => Tree::S,
            Node::App(left, right) => Tree::App(
                Box::new(self.materialize(left)),
                Box::new(self.materialize(right)),
            ),
        }
    }

    fn apply_selector(
        &mut self,
        n: usize,
        zero: Id,
        positive: Id,
        next: Id,
    ) -> Result<Id, &'static str> {
        let selector = self.tower(n)?;
        let head_x = self.app(0, selector)?;
        let head_xy = self.app(head_x, zero)?;
        let head_xyz = self.app(head_xy, positive)?;
        self.app(head_xyz, next)
    }

    fn find_next_dispatch(
        &mut self,
        mut term: Id,
    ) -> Result<Option<(Id, Id, Id, usize)>, &'static str> {
        const STEP_CAP: usize = 8_192;
        const LEAF_CAP: usize = 4_194_304;
        for steps in 0..=STEP_CAP {
            if steps > 0 {
                if let Some((counter, first, second)) = self.dispatch(term) {
                    return Ok(Some((counter, first, second, steps)));
                }
            }
            let Some(next) = self.lo_step(term)? else {
                return Ok(None);
            };
            if self.leaves[next] > LEAF_CAP {
                return Err("leaf-cap");
            }
            term = next;
        }
        Err("step-cap")
    }

    fn candidate_hit(
        &mut self,
        zero: Id,
        positive: Id,
        next: Id,
    ) -> Result<Option<((Id, Id), (Id, Id), usize)>, &'static str> {
        let mut zero_pair = None;
        let mut positive_pair = None;
        let mut max_steps = 0;
        for input in 0..=3 {
            let expected = self.tower(if input == 0 { 0 } else { input - 1 })?;
            let start = self.apply_selector(input, zero, positive, next)?;
            let Some((counter, first, second, steps)) = self.find_next_dispatch(start)? else {
                return Ok(None);
            };
            if counter != expected {
                return Ok(None);
            }
            max_steps = max_steps.max(steps);
            let pair = (first, second);
            if input == 0 {
                zero_pair = Some(pair);
            } else if let Some(previous) = positive_pair {
                if previous != pair {
                    return Ok(None);
                }
            } else {
                positive_pair = Some(pair);
            }
        }
        let (Some(zero_pair), Some(positive_pair)) = (zero_pair, positive_pair) else {
            return Ok(None);
        };
        if zero_pair == positive_pair {
            Ok(None)
        } else {
            Ok(Some((zero_pair, positive_pair, max_steps)))
        }
    }
}

fn main() -> Result<(), &'static str> {
    let candidates = controls(3);
    let total = candidates.len().pow(3);
    let (
        mut hits,
        mut resolved_nonhits,
        mut unresolved_steps,
        mut unresolved_leaves,
        mut unresolved_nodes,
        mut total_dag_nodes,
        mut max_candidate_dag_nodes,
    ) = (0usize, 0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    for zero in &candidates {
        for positive in &candidates {
            for next in &candidates {
                let mut arena = Arena::new();
                let zero = arena.import_control(&zero)?;
                let positive = arena.import_control(&positive)?;
                let next = arena.import_control(&next)?;
                match arena.candidate_hit(zero, positive, next) {
                    Ok(Some((zero_pair, positive_pair, steps))) => {
                        hits += 1;
                        println!(
                            "hit zero={} positive={} next={} zero_state=({}, {}) positive_state=({}, {}) max_steps={steps}",
                            arena.show(zero), arena.show(positive), arena.show(next),
                            arena.show(zero_pair.0), arena.show(zero_pair.1),
                            arena.show(positive_pair.0), arena.show(positive_pair.1),
                        );
                    }
                    Ok(None) => resolved_nonhits += 1,
                    Err("step-cap") => unresolved_steps += 1,
                    Err("leaf-cap") => unresolved_leaves += 1,
                    Err("node-cap") => unresolved_nodes += 1,
                    Err(other) => return Err(other),
                }
                total_dag_nodes += arena.nodes.len();
                max_candidate_dag_nodes = max_candidate_dag_nodes.max(arena.nodes.len());
            }
        }
    }
    println!(
        "a03_hashconsed_branch_controls={} max_control_leaves=3 inputs=0..3 expected_next_counter=T0_or_Tn_minus_1 step_cap=8192 leaf_cap=4194304 per_candidate_node_cap=2000000 total_dag_nodes={} max_candidate_dag_nodes={} hits={} resolved_nonhits={} unresolved_step_cap={} unresolved_leaf_cap={} unresolved_node_cap={}",
        total, total_dag_nodes, max_candidate_dag_nodes, hits, resolved_nonhits, unresolved_steps,
        unresolved_leaves, unresolved_nodes
    );
    Ok(())
}

#[cfg(test)]
#[derive(Clone, Debug, Eq, PartialEq)]
enum Tree {
    S,
    App(Box<Tree>, Box<Tree>),
}

#[cfg(test)]
fn tree_app(left: Tree, right: Tree) -> Tree {
    Tree::App(Box::new(left), Box::new(right))
}

#[cfg(test)]
fn tree_root_contract(term: &Tree) -> Option<Tree> {
    let Tree::App(xyz, z) = term else { return None };
    let Tree::App(xy, y) = xyz.as_ref() else {
        return None;
    };
    let Tree::App(head, x) = xy.as_ref() else {
        return None;
    };
    if **head != Tree::S {
        return None;
    }
    Some(tree_app(
        tree_app((**x).clone(), (**z).clone()),
        tree_app((**y).clone(), (**z).clone()),
    ))
}

#[cfg(test)]
fn tree_lo_step(term: &Tree) -> Option<Tree> {
    if let Some(next) = tree_root_contract(term) {
        return Some(next);
    }
    let Tree::App(left, right) = term else {
        return None;
    };
    if let Some(next_left) = tree_lo_step(left) {
        return Some(tree_app(next_left, (**right).clone()));
    }
    tree_lo_step(right).map(|next_right| tree_app((**left).clone(), next_right))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hash_consed_lo_steps_match_tree_reduction() {
        let candidates = controls(3);
        for zero in &candidates {
            for positive in &candidates {
                for next in &candidates {
                    let mut arena = Arena::new();
                    let zero = arena.import_control(zero).unwrap();
                    let positive = arena.import_control(positive).unwrap();
                    let next = arena.import_control(next).unwrap();
                    for input in 0..=3 {
                        let mut state = arena.apply_selector(input, zero, positive, next).unwrap();
                        for _ in 0..8 {
                            let tree = arena.materialize(state);
                            let expected = tree_lo_step(&tree);
                            let actual = arena.lo_step(state).unwrap();
                            assert_eq!(actual.map(|id| arena.materialize(id)), expected);
                            let Some(actual) = actual else { break };
                            state = actual;
                            if arena.leaves[state] > 50_000 {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
}

"""Reproduce the two-state first-layer counterexample to the B09 Rust fold."""

from itertools import product


S = "S"
op_table = ((1, 0), (1, 1))
s0 = 0


def op(left, right):
    return op_table[left][right]


def app(left, right):
    return (left, right)


def eval_term(term):
    if term == S:
        return s0
    return op(eval_term(term[0]), eval_term(term[1]))


def root_redex_arguments(term):
    if term == S:
        return None
    args = []
    head = term
    while head != S:
        if head == S or not isinstance(head, tuple):
            return None
        args.append(head[1])
        head = head[0]
    if len(args) != 3:
        return None
    return tuple(reversed(args))


def successors(term):
    args = root_redex_arguments(term)
    if args is not None:
        a, b, c = args
        yield app(app(a, c), app(b, c))
    if term != S:
        for reduct in successors(term[0]):
            yield app(reduct, term[1])
        for reduct in successors(term[1]):
            yield app(term[0], reduct)


def future_states(start):
    seen = {start}
    todo = [start]
    while todo:
        term = todo.pop()
        for reduct in successors(term):
            if reduct not in seen:
                seen.add(reduct)
                todo.append(reduct)
                assert len(seen) <= 16
    return {eval_term(term) for term in seen}


def chain_table_base(s, op, A, B):
    ss = op(s, s)
    y0 = {op(s, q) for q in A}
    pre = {op(op(ss, q), r) for q in y0 for r in B}
    post = {
        op(op(s, r1), op(op(s, q), r2))
        for q in A for r1 in B for r2 in B
    }
    return pre | post


def chain_table_step(s, op, y_map, table, A, B):
    ss = op(s, s)
    y_next = {op(ss, y_map(q)) for q in A}
    pre = {op(op(ss, q), r) for q in y_next for r in B}
    post = {op(op(s, r), q) for r in B for q in table}
    return pre | post


def chain_y(depth, d):
    result = app(S, d)
    for _ in range(depth):
        result = app(app(S, S), result)
    return result


def chain(depth, d, w):
    return app(app(app(S, S), chain_y(depth, d)), w)


d = app(S, S)
w = app(S, S)
ss = op(s0, s0)
A = {eval_term(d)}
B = {eval_term(w)}
assert A == B == {1}

# Exact P_0 table and P_1 recurrence from b09ChainP0TableBase and
# b09ChainTableStep, specialized to singleton slot future sets.
y0 = {op(s0, q) for q in A}
T0 = {op(op(ss, q), r) for q in y0 for r in B}
T0 |= {
    op(op(s0, r1), op(op(s0, q), r2))
    for q in A for r1 in B for r2 in B
}
y1 = {op(ss, q) for q in y0}
pre1 = {op(op(ss, q), r) for q in y1 for r in B}
post1 = {op(op(s0, r), p) for r in B for p in T0}
T1 = pre1 | post1

# Direct term states: enumerate all contextual redexes from each closed source.
p0 = chain(0, d, w)
p1 = chain(1, d, w)
y1_term = chain_y(1, d)
p1_root_reduct = app(app(S, w), app(y1_term, w))
exact_p0 = future_states(p0)
exact_p1 = future_states(p1)
assert list(successors(p1)) == [p1_root_reduct]
assert len(list(successors(p1_root_reduct))) == 1
assert not list(successors(next(successors(p1_root_reduct))))

# Before the fix, the first S S layer retained T0; after it, every such
# layer advances exactly once to T1.
old_fold_p1 = T0
corrected_fold_p1 = T1
assert y0 == {0} and y1 == {1}
assert T0 == exact_p0 == {1}
assert T1 == exact_p1 == {0, 1}
assert old_fold_p1 != exact_p1
assert corrected_fold_p1 == exact_p1

# Audit the phase indexing over every two-state deterministic operation,
# both choices of leaf state, all slot-state subsets and depths through 8.
two_state_cases = 0
old_fold_mismatches = 0
for leaf in range(2):
    for values in product(range(2), repeat=4):
        algebra_op = lambda left, right, v=values: v[2 * left + right]
        for a_mask in range(4):
            slot_a = {q for q in range(2) if a_mask >> q & 1}
            for b_mask in range(4):
                slot_b = {q for q in range(2) if b_mask >> q & 1}
                exact_table = chain_table_base(leaf, algebra_op, slot_a, slot_b)
                fixed_table = exact_table
                old_table = exact_table
                y_map = lambda q, l=leaf, f=algebra_op: f(l, q)
                for depth in range(1, 9):
                    next_exact = chain_table_step(
                        leaf, algebra_op, y_map, exact_table, slot_a, slot_b
                    )
                    next_fixed = chain_table_step(
                        leaf, algebra_op, y_map, fixed_table, slot_a, slot_b
                    )
                    next_old = (
                        old_table if depth == 1 else chain_table_step(
                            leaf, algebra_op, y_map, old_table, slot_a, slot_b
                        )
                    )
                    assert next_fixed == next_exact
                    old_fold_mismatches += next_old != next_exact
                    exact_table, fixed_table, old_table = (
                        next_exact, next_fixed, next_old
                    )
                    y_map = lambda q, y=y_map, ss=algebra_op(leaf, leaf), f=algebra_op: f(ss, y(q))
                    two_state_cases += 1

assert two_state_cases == 4096
assert old_fold_mismatches > 0

print("Y0_states=[0]")
print("Y1_states=[1]")
print("P0_exact=[1]")
print("P1_exact=[0, 1]")
print("old_fold_P1=[1]")
print("corrected_fold_P1=[0, 1]")
print(f"two_state_table_depth_cases={two_state_cases}")
print(f"old_fold_mismatches={old_fold_mismatches}")

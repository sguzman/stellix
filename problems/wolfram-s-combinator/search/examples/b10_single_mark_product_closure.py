"""Bounded closure probe for the exact single-hole product summary."""

from collections import deque
from pathlib import Path
import re
import sys


SOURCE = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = SOURCE.read_text()


def read_rows(name, size):
    match = re.search(r"def " + name + r"\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
    if match is None:
        raise SystemExit(f"could not locate {name}")
    rows = [
        [int(x) for x in re.findall(r"\d+", row)]
        for row in re.findall(r"#\[([^\]]*)\]", match.group(1))
    ]
    if len(rows) != size or any(len(row) != size for row in rows):
        raise SystemExit(f"unexpected {name} shape")
    return rows


def read_vector(name, size):
    match = re.search(r"def " + name + r"\b.*?:=\s*#\[(.*?)\]", source, re.S)
    if match is None:
        raise SystemExit(f"could not locate {name}")
    values = [int(x) for x in re.findall(r"\d+", match.group(1))]
    if len(values) != size:
        raise SystemExit(f"unexpected {name} length")
    return values


op_table = read_rows("exclusionTable", 60)
f3_table = read_rows("f3Table", 23)
f3_projection = read_vector("exclusionFProjection", 60)
g_projection = read_vector("exclusionGProjection", 60)
g_table = read_rows("gTable", 26)
mask_match = re.search(
    r"abbrev gAccept \(x : Fin 26\) : Prop := \((\d+) : Nat\)", source
)
if mask_match is None or int(mask_match.group(1)) != 67108855:
    raise SystemExit("the pinned G acceptance mask changed")
g_accept_mask = int(mask_match.group(1))


def op(left, right):
    return op_table[left][right]


for x in range(60):
    for y in range(60):
        out = op(x, y)
        if f3_projection[out] != f3_table[f3_projection[x]][f3_projection[y]]:
            raise SystemExit("F3 product projection mismatch")
        if g_projection[out] != g_table[g_projection[x]][g_projection[y]]:
            raise SystemExit("G product projection mismatch")


def image(mask, sibling, left):
    result = 0
    while mask:
        bit = mask & -mask
        state = bit.bit_length() - 1
        result |= 1 << (op(state, sibling) if left else op(sibling, state))
        mask ^= bit
    return result


# State is (ordinary evaluation, set of all single-hole projection states).
def app(left, right):
    ql, ml = left
    qr, mr = right
    return (op(ql, qr), image(ml, qr, True) | image(mr, ql, False))


def marked_states(state):
    mask = state[1]
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def accepted_g(q):
    return bool(g_accept_mask & (1 << g_projection[q]))


# Pure closed terms have no marked projections.
pure = {0}
while True:
    larger = pure | {op(x, y) for x in pure for y in pure}
    if larger == pure:
        break
    pure = larger
if len(pure) != 37:
    raise SystemExit(f"unexpected pure algebra size: {len(pure)}")

# Exact state of f3Seed with S=0 and its single hole=1.
S, H = (0, 0), (0, 1 << 1)
a = app(app(S, S), S)
p = app(app(S, a), S)
d = app(app(S, p), app(S, H))
seed = app(app(app(S, app(S, S)), S), d)
if seed[0] != 15 or seed[1] != (1 << 53):
    raise SystemExit(
        f"unexpected f3Seed single-mark state: q={seed[0]} "
        f"marked={list(marked_states(seed))}"
    )

# Close seed contexts under arbitrary left/right pure siblings.
pure_states = {(q, 0) for q in pure}
context = {seed}
frontier = deque([seed])
while frontier:
    current = frontier.popleft()
    for sibling in pure_states:
        for result in (app(current, sibling), app(sibling, current)):
            if result not in context:
                context.add(result)
                frontier.append(result)

context_marked = [q for state in context for q in marked_states(state)]
context_accept_all = [
    state for state in context
    if all(accepted_g(q) for q in marked_states(state))
]
print(f"pure_state_count={len(pure)}")
print(f"seed_product_state={seed[0]} seed_marked={list(marked_states(seed))}")
print(f"seed_context_state_count={len(context)}")
print(f"seed_context_signatures={sorted(context)}")
print(f"seed_context_marked_projection_values={sorted(set(context_marked))}")
print(f"seed_context_all_marked_G_accepting={len(context_accept_all)}")

# Exact bottom-up closure over all templates, with a strict cardinality stop.
states = {(0, 0), (0, 1 << 1)}
representatives = {(0, 0): "S", (0, 1 << 1): "h"}
frontier = deque(states)
cap = 1000
while frontier:
    current = frontier.popleft()
    for other in tuple(states):
        for result in (app(current, other), app(other, current)):
            if result not in states:
                states.add(result)
                if result == app(current, other):
                    representatives[result] = (representatives[current], representatives[other])
                else:
                    representatives[result] = (representatives[other], representatives[current])
                frontier.append(result)
                if len(states) > cap:
                    print(f"template_closure=stopped_over_cap cap={cap} lower_bound={len(states)}")
                    raise SystemExit(0)

marked_values = {q for state in states for q in marked_states(state)}
marked_states_only = [state for state in states if state[1]]
all_marked_accepting = sum(
    all(accepted_g(q) for q in marked_states(state)) for state in marked_states_only
)
any_marked_core = sum(
    any(f3_projection[q] in {16, 19, 20} for q in marked_states(state))
    for state in marked_states_only
)
print(f"template_closure=complete state_count={len(states)}")
print(f"template_states_with_marker={len(marked_states_only)}")
print(f"template_marked_projection_values={len(marked_values)}")
print(f"template_states_all_marked_G_accepting={all_marked_accepting}")
print(f"template_states_with_marked_F3_core={any_marked_core}")


def render(term):
    if isinstance(term, str):
        return term
    return f"({render(term[0])} {render(term[1])})"


def evaluate_term(term):
    if term == "S":
        return (0, 0)
    if term == "h":
        return (0, 1 << 1)
    return app(evaluate_term(term[0]), evaluate_term(term[1]))


def spine(term):
    arguments = []
    while not isinstance(term, str):
        arguments.append(term[1])
        term = term[0]
    arguments.reverse()
    return term, arguments

if "--root-candidate-count" in sys.argv:
    # Index root prefixes first; count only triples whose source summary is in
    # the seed-context set. This avoids evaluating target projections yet.
    prefixes = {}
    for x in states:
        for y in states:
            prefix = app(app(S, x), y)
            prefixes.setdefault(prefix, []).append((x, y))
    candidate_prefix_z = 0
    candidate_triples = 0
    for prefix, xy_pairs in prefixes.items():
        for z in states:
            if app(prefix, z) in context:
                candidate_prefix_z += 1
                candidate_triples += len(xy_pairs)
    print(f"root_prefix_states={len(prefixes)}")
    print(f"root_prefix_z_pairs_matching_seed_context={candidate_prefix_z}")
    print(f"root_argument_triples_to_check={candidate_triples}")

if "--verify-root-edge" in sys.argv:
    # Independently replay the candidate found by the bitset search: the
    # source signature is also realized by a pure context around f3Seed.
    x, y, z = (38, 0), (23, 1 << 29), (8, 0)
    if any(arg not in states for arg in (x, y, z)):
        raise SystemExit("root-edge argument summary is not template-reachable")
    source_state = app(app(app(S, x), y), z)
    target_state = app(app(x, z), app(y, z))
    if source_state != (31, 1 << 3) or source_state not in context:
        raise SystemExit(f"root source check failed: {source_state}")
    if target_state != (31, 1 << 48) or not all(
        accepted_g(q) for q in marked_states(target_state)
    ):
        raise SystemExit(f"root target check failed: {target_state}")
    print(f"verified_abstract_root_edge={source_state}->{target_state}")
    print(
        "source_mark_G="
        f"{g_projection[3]} accepted={accepted_g(3)}; "
        f"target_mark_G={g_projection[48]} accepted={accepted_g(48)}"
    )
    arg_terms = tuple(representatives[arg] for arg in (x, y, z))
    source_term = (("S", arg_terms[0]), arg_terms[1])
    source_term = (source_term, arg_terms[2])
    target_term = ((arg_terms[0], arg_terms[2]), (arg_terms[1], arg_terms[2]))
    if evaluate_term(source_term) != source_state or evaluate_term(target_term) != target_state:
        raise SystemExit("direct term-tree evaluation disagrees with the abstract edge")
    print(f"root_source_term={render(source_term)}")
    print(f"root_target_term={render(target_term)}")
    root_head, root_args = spine(source_term)
    print(f"root_source_spine=head:{root_head} arity:{len(root_args)}")

    # Find a concrete pure context around the literal f3Seed with the same
    # signature, then compare its root descriptor with this redex.
    S_term, h_term = "S", "h"
    a_term = ((S_term, S_term), S_term)
    p_term = ((S_term, a_term), S_term)
    d_term = ((S_term, p_term), (S_term, h_term))
    seed_term = (((S_term, (S_term, S_term)), S_term), d_term)
    if evaluate_term(seed_term) != seed:
        raise SystemExit("literal f3Seed term does not match its single-mark state")
    context_terms = {seed: seed_term}
    context_frontier = deque([seed])
    while context_frontier:
        current = context_frontier.popleft()
        for q in pure:
            sibling = (q, 0)
            for result, term in (
                (app(current, sibling), (context_terms[current], representatives[sibling])),
                (app(sibling, current), (representatives[sibling], context_terms[current])),
            ):
                if result in context and result not in context_terms:
                    context_terms[result] = term
                    context_frontier.append(result)
    context_term = context_terms[source_state]
    if evaluate_term(context_term) != source_state:
        raise SystemExit("context representative disagrees with its summary")
    context_head, context_args = spine(context_term)
    context_arg_states = [evaluate_term(arg) for arg in context_args[:3]]
    print(f"matching_seed_context_term={render(context_term)}")
    print(
        "matching_seed_context_spine="
        f"head:{context_head} arity:{len(context_args)} "
        f"first3:{context_arg_states}"
    )

    if "--arity-context-check" in sys.argv:
        arity_cap = 4  # Distinguish 3 from 4; collapse larger arities.
        pure_shapes = {(0, 0)}
        changed = True
        while changed:
            changed = False
            snapshot = tuple(pure_shapes)
            for ql, al in snapshot:
                for qr, _ar in snapshot:
                    result = (op(ql, qr), min(arity_cap, al + 1))
                    if result not in pure_shapes:
                        pure_shapes.add(result)
                        changed = True

        pure_shape_states = tuple(((q, 0), arity) for q, arity in pure_shapes)

        def context_shapes(start, start_arity):
            reached = {(start, start_arity)}
            work = deque(reached)
            while work:
                current, arity = work.popleft()
                for sibling, sibling_arity in pure_shape_states:
                    candidates = (
                        (app(current, sibling), min(arity_cap, arity + 1)),
                        (app(sibling, current), min(arity_cap, sibling_arity + 1)),
                    )
                    for candidate in candidates:
                        if candidate not in reached:
                            reached.add(candidate)
                            work.append(candidate)
            return reached

        _, seed_args = spine(seed_term)
        seed_shapes = context_shapes(seed, min(arity_cap, len(seed_args)))
        _, target_args = spine(target_term)
        lifted_edges = {
            (source_state, target_state, len(root_args), len(target_args))
        }
        edge_frontier = deque(lifted_edges)
        while edge_frontier:
            src, dst, src_arity, dst_arity = edge_frontier.popleft()
            for sibling, sibling_arity in pure_shape_states:
                candidates = (
                    (
                        app(src, sibling), app(dst, sibling),
                        min(arity_cap, src_arity + 1),
                        min(arity_cap, dst_arity + 1),
                    ),
                    (
                        app(sibling, src), app(sibling, dst),
                        min(arity_cap, sibling_arity + 1),
                        min(arity_cap, sibling_arity + 1),
                    ),
                )
                for candidate in candidates:
                    if candidate not in lifted_edges:
                        lifted_edges.add(candidate)
                        edge_frontier.append(candidate)

        matching_edges = [
            edge for edge in lifted_edges
            if (edge[0], edge[2]) in seed_shapes
            and all(accepted_g(q) for q in marked_states(edge[1]))
        ]
        print(f"pure_state_arity_shapes={len(pure_shapes)}")
        print(f"seed_context_summary_arity_states={len(seed_shapes)}")
        print(f"lifted_witness_edges={len(lifted_edges)}")
        print(f"arity_context_accepted_matches={len(matching_edges)}")
        if matching_edges:
            print(f"first_arity_context_match={matching_edges[0]}")

        right_s_source = app(source_state, S)
        right_s_target = app(target_state, S)
        right_s_source_arity = min(arity_cap, len(root_args) + 1)
        right_s_target_arity = min(arity_cap, len(target_args) + 1)
        right_s_edge = (
            right_s_source, right_s_target,
            right_s_source_arity, right_s_target_arity,
        )
        if right_s_edge not in lifted_edges or \
           (right_s_source, right_s_source_arity) not in seed_shapes or \
           not all(accepted_g(q) for q in marked_states(right_s_target)):
            raise SystemExit("right-S contextual collision check failed")
        wrapped_source = (source_term, "S")
        wrapped_target = (target_term, "S")
        if evaluate_term(wrapped_source) != right_s_source or \
           evaluate_term(wrapped_target) != right_s_target:
            raise SystemExit("right-S term evaluation disagrees with its edge")
        _, wrapped_args = spine(wrapped_source)
        print(
            "right_S_context_edge="
            f"{right_s_source}->{right_s_target} "
            f"arities={right_s_source_arity}/{right_s_target_arity}"
        )
        print(f"right_S_source_first3={[evaluate_term(a) for a in wrapped_args[:3]]}")
        print(f"right_S_context_source={render(wrapped_source)}")
        print(f"right_S_context_target={render(wrapped_target)}")

if "--root-accepted-escape" in sys.argv:
    # Precompute the application map and G-acceptance conditions as bitsets.
    # For target ((x z)(y z)), each marked projection must satisfy the
    # corresponding context-specific good-state mask.
    app_table = {
        (left, right): app(left, right)
        for left in states
        for right in states
    }
    good_op = [
        [accepted_g(op(left, right)) for right in range(60)]
        for left in range(60)
    ]
    allow_x, allow_y, allow_z = {}, {}, {}
    for qz in range(60):
        for qy in range(60):
            qyz = op(qy, qz)
            allowed = 0
            for m in range(60):
                if good_op[op(m, qz)][qyz]:
                    allowed |= 1 << m
            allow_x[qz, qy] = allowed
    for qx in range(60):
        for qz in range(60):
            qxz = op(qx, qz)
            allowed = 0
            for m in range(60):
                if good_op[qxz][op(m, qz)]:
                    allowed |= 1 << m
            allow_y[qx, qz] = allowed
    for qx in range(60):
        for qy in range(60):
            for qz in range(60):
                qxz, qyz = op(qx, qz), op(qy, qz)
                allowed = 0
                for m in range(60):
                    if good_op[op(qx, m)][qyz] and good_op[qxz][op(qy, m)]:
                        allowed |= 1 << m
                allow_z[qx, qy, qz] = allowed

    prefix_pairs = {}
    for x in states:
        for y in states:
            prefix = app_table[app_table[S, x], y]
            prefix_pairs.setdefault(prefix, []).append((x, y))

    escape = None
    examined = 0
    for prefix, xy_pairs in prefix_pairs.items():
        for z in states:
            source_state = app_table[prefix, z]
            if source_state not in context:
                continue
            for x, y in xy_pairs:
                examined += 1
                qx, mx = x
                qy, my = y
                qz, mz = z
                if (mx & ~allow_x[qz, qy]) == 0 and \
                   (my & ~allow_y[qx, qz]) == 0 and \
                   (mz & ~allow_z[qx, qy, qz]) == 0:
                    escape = (source_state, x, y, z)
                    break
            if escape is not None:
                break
        if escape is not None:
            break

    print(f"root_candidate_triples_examined={examined}")
    if escape is None:
        print("root_context_abstract_escape=none_found")
    else:
        source_state, x, y, z = escape
        qx, mx = x
        qy, my = y
        qz, mz = z
        qxz, qyz = op(qx, qz), op(qy, qz)
        target_mask = 0
        for m in marked_states(x):
            target_mask |= 1 << op(op(m, qz), qyz)
        for m in marked_states(y):
            target_mask |= 1 << op(qxz, op(m, qz))
        for m in marked_states(z):
            target_mask |= 1 << op(op(qx, m), qyz)
            target_mask |= 1 << op(qxz, op(qy, m))
        print(
            "root_context_abstract_escape="
            f"source={source_state} args=({x},{y},{z}) "
            f"target={(op(qxz, qyz), target_mask)}"
        )

"""Bounded closure probe for the exact single-hole product summary."""

from collections import deque
from functools import lru_cache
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

    if "--left-s-context-check" in sys.argv:
        left_source = app(S, source_state)
        left_target = app(S, target_state)
        if left_source not in context:
            raise SystemExit("left-S source summary is not in seed-context closure")
        accepted = bool(list(marked_states(left_target))) and all(
            accepted_g(q) for q in marked_states(left_target)
        )
        left_source_term = ("S", source_term)
        left_target_term = ("S", target_term)
        if evaluate_term(left_source_term) != left_source or \
           evaluate_term(left_target_term) != left_target:
            raise SystemExit("left-S term evaluation disagrees with its summaries")
        left_seed_term = ("S", context_term)
        source_descriptor = (
            left_source,
            min(4, len(spine(left_source_term)[1])),
            tuple(evaluate_term(arg) for arg in spine(left_source_term)[1][:3]),
        )
        seed_descriptor = (
            evaluate_term(left_seed_term),
            min(4, len(spine(left_seed_term)[1])),
            tuple(evaluate_term(arg) for arg in spine(left_seed_term)[1][:3]),
        )
        if source_descriptor != seed_descriptor or \
           evaluate_term(left_seed_term) != left_source:
            raise SystemExit("left-S head descriptor collision check failed")
        print(f"left_S_context_edge={left_source}->{left_target}")
        print(f"left_S_target_all_marked_G_accepting={accepted}")
        print(f"left_S_marked_G={[(q, g_projection[q], accepted_g(q)) for q in marked_states(left_target)]}")
        print(f"left_S_shared_head_descriptor={source_descriptor}")
        print(f"left_S_source_term={render(left_source_term)}")
        print(f"left_S_matching_seed_context_term={render(left_seed_term)}")
        print(f"left_S_target_term={render(left_target_term)}")

    if "--nested-left-s-chain" in sys.argv:
        source_k, target_k, context_k = source_term, target_term, context_term

        def leaf_count(term):
            if isinstance(term, str):
                return 1
            return leaf_count(term[0]) + leaf_count(term[1])

        print(
            "nested_family_leaf_counts_at_zero="
            f"source:{leaf_count(source_k)} target:{leaf_count(target_k)} "
            f"context:{leaf_count(context_k)}"
        )
        if leaf_count(source_k) - leaf_count(context_k) != 2 or \
           leaf_count(target_k) - leaf_count(source_k) != 3:
            raise SystemExit("nested family leaf-count identity failed")
        seen_targets = {}
        orbit = []
        source_orbit = []
        repeated_at = None
        for k in range(260):
            source_sig = evaluate_term(source_k)
            target_sig = evaluate_term(target_k)
            context_sig = evaluate_term(context_k)
            if source_sig != context_sig:
                raise SystemExit(f"nested context signature mismatch at depth {k}")
            source_orbit.append((k, source_sig))
            if target_sig in seen_targets:
                repeated_at = (seen_targets[target_sig], k)
                break
            seen_targets[target_sig] = k
            marked = list(marked_states(target_sig))
            orbit.append((k, marked, [g_projection[q] for q in marked],
                          bool(marked) and all(accepted_g(q) for q in marked)))
            source_k = ("S", source_k)
            target_k = ("S", target_k)
            context_k = ("S", context_k)
        if repeated_at is None:
            raise SystemExit("target summary did not repeat within 260 states")
        cycle_start, cycle_end = repeated_at
        cycle = orbit[cycle_start:cycle_end]
        accepted_cycle = [entry for entry in cycle if entry[3]]
        print(f"nested_left_S_orbit_prefix={orbit[:min(8, len(orbit))]}")
        print(f"nested_left_S_source_prefix={source_orbit[:min(8, len(source_orbit))]}")
        print(f"nested_LO_redex_addresses={['root' if k == 0 else 'R'*k for k, *_ in source_orbit[:min(8, len(source_orbit))]]}")
        print(f"nested_left_S_cycle_start={cycle_start} period={cycle_end-cycle_start}")
        print(f"nested_left_S_cycle_G={[(e[2], e[3]) for e in cycle]}")
        print(f"nested_left_S_cycle_has_accepted_target={bool(accepted_cycle)}")

    if "--size-mod3-context-check" in sys.argv:
        def count_leaves(term):
            if isinstance(term, str):
                return 1
            return count_leaves(term[0]) + count_leaves(term[1])

        # Exact finite algebra of pure Q-state and leaf-count residues.
        pure_mod3 = {(0, 1)}
        pure_frontier = deque(pure_mod3)
        while pure_frontier:
            current = pure_frontier.popleft()
            for other in tuple(pure_mod3):
                for result in (
                    (op(current[0], other[0]), (current[1] + other[1]) % 3),
                    (op(other[0], current[0]), (other[1] + current[1]) % 3),
                ):
                    if result not in pure_mod3:
                        pure_mod3.add(result)
                        pure_frontier.append(result)

        def context_mod3_closure(start):
            reached = {start}
            work = deque([start])
            while work:
                summary, residue = work.popleft()
                for q, sibling_residue in pure_mod3:
                    for result in (
                        (app(summary, (q, 0)), (residue + sibling_residue) % 3),
                        (app((q, 0), summary), (residue + sibling_residue) % 3),
                    ):
                        if result not in reached:
                            reached.add(result)
                            work.append(result)
                if len(reached) > 1000:
                    return reached, False
            return reached, True

        seed_labeled, seed_complete = context_mod3_closure(
            (seed, count_leaves(seed_term) % 3)
        )
        edge_start = (
            source_state, target_state,
            count_leaves(source_term) % 3,
            count_leaves(target_term) % 3,
        )
        lifted_labeled = {edge_start}
        work = deque([edge_start])
        lift_complete = True
        while work:
            src, dst, src_residue, dst_residue = work.popleft()
            for q, sibling_residue in pure_mod3:
                candidates = (
                    (
                        app(src, (q, 0)), app(dst, (q, 0)),
                        (src_residue + sibling_residue) % 3,
                        (dst_residue + sibling_residue) % 3,
                    ),
                    (
                        app((q, 0), src), app((q, 0), dst),
                        (src_residue + sibling_residue) % 3,
                        (dst_residue + sibling_residue) % 3,
                    ),
                )
                for candidate in candidates:
                    if candidate not in lifted_labeled:
                        lifted_labeled.add(candidate)
                        work.append(candidate)
                        if len(lifted_labeled) > 1000:
                            lift_complete = False
                            work.clear()
                            break
                if not lift_complete:
                    break

        matches = [
            edge for edge in lifted_labeled
            if (edge[0], edge[2]) in seed_labeled
            and all(accepted_g(q) for q in marked_states(edge[1]))
        ]
        print(f"pure_Q_leaf_mod3_states={len(pure_mod3)}")
        print(f"seed_context_Q_leaf_mod3_states={len(seed_labeled)} complete={seed_complete}")
        print(f"witness_context_lifted_edges={len(lifted_labeled)} complete={lift_complete}")
        print(f"size_mod3_accepted_matches={len(matches)}")
        if matches:
            print(f"first_size_mod3_match={matches[0]}")

    if "--combined-context-check" in sys.argv:
        descriptor_cap = 512
        arity_cap = 4

        def descriptor(term):
            head, args = spine(term)
            if head != "S":
                raise SystemExit("combined descriptor expects an S-headed term")
            return (
                evaluate_term(term),
                count_leaves(term) % 3,
                min(arity_cap, len(args)),
                tuple(evaluate_term(arg) for arg in args[:3]),
            )

        def app_descriptor(left, right):
            lsummary, lresidue, larity, largs = left
            rsummary, rresidue, _rarity, _rargs = right
            args = largs if len(largs) == 3 else largs + (rsummary,)
            return (
                app(lsummary, rsummary),
                (lresidue + rresidue) % 3,
                min(arity_cap, larity + 1),
                args,
            )

        pure_descriptors = {descriptor("S")}
        work = deque(pure_descriptors)
        pure_complete = True
        while work:
            current = work.popleft()
            for other in tuple(pure_descriptors):
                for result in (
                    app_descriptor(current, other),
                    app_descriptor(other, current),
                ):
                    if result not in pure_descriptors:
                        pure_descriptors.add(result)
                        work.append(result)
                        if len(pure_descriptors) > descriptor_cap:
                            pure_complete = False
                            work.clear()
                            break
                if not pure_complete:
                    break
        print(
            "combined_pure_descriptor_closure="
            f"{len(pure_descriptors)} complete={pure_complete} cap={descriptor_cap}"
        )
        if not pure_complete:
            raise SystemExit(0)

        seed_descriptor = descriptor(seed_term)
        seed_descriptors = {seed_descriptor}
        work = deque([seed_descriptor])
        seed_complete = True
        while work:
            current = work.popleft()
            for sibling in pure_descriptors:
                for result in (
                    app_descriptor(current, sibling),
                    app_descriptor(sibling, current),
                ):
                    if result not in seed_descriptors:
                        seed_descriptors.add(result)
                        work.append(result)
                        if len(seed_descriptors) > descriptor_cap:
                            seed_complete = False
                            work.clear()
                            break
                if not seed_complete:
                    break
        print(
            "combined_seed_context_closure="
            f"{len(seed_descriptors)} complete={seed_complete}"
        )
        if not seed_complete:
            raise SystemExit(0)

        edge_descriptor = (descriptor(source_term), descriptor(target_term))
        lifted_descriptors = {edge_descriptor}
        work = deque([edge_descriptor])
        edge_complete = True
        while work:
            src, dst = work.popleft()
            for sibling in pure_descriptors:
                for result in (
                    (app_descriptor(src, sibling), app_descriptor(dst, sibling)),
                    (app_descriptor(sibling, src), app_descriptor(sibling, dst)),
                ):
                    if result not in lifted_descriptors:
                        lifted_descriptors.add(result)
                        work.append(result)
                        if len(lifted_descriptors) > descriptor_cap:
                            edge_complete = False
                            work.clear()
                            break
                if not edge_complete:
                    break
        matches = [
            (src, dst) for src, dst in lifted_descriptors
            if src in seed_descriptors
            and all(accepted_g(q) for q in marked_states(dst[0]))
        ]
        print(
            "combined_lifted_edge_closure="
            f"{len(lifted_descriptors)} complete={edge_complete}"
        )
        print(f"combined_accepted_matches={len(matches)}")
        if matches:
            print(f"first_combined_match={matches[0]}")

    if "--descriptor-growth-audit" in sys.argv:
        # Isolate which retained feature causes the combined pure carrier to
        # exceed its fixed cap. This is only a carrier-size audit, not a
        # rewrite-closure or Pre*(G) computation.
        descriptor_cap = 512
        feature_sets = (
            ("summary", 0, False, None, False),
            ("summary+mod3", 0, True, None, False),
            ("summary+arity4", 0, False, 4, False),
            ("summary+arg1", 1, False, None, False),
            ("summary+arg2", 2, False, None, False),
            ("summary+arg3", 3, False, None, False),
            ("summary+arg1+arity4", 1, False, 4, False),
            ("summary+arg1+arity2plus", 1, False, 2, False),
            ("summary+arg1+mod3", 1, True, None, False),
            ("summary+arg1+arg1arity4", 1, False, 4, True),
        )

        def growth_leaf_count(term):
            if isinstance(term, str):
                return 1
            return growth_leaf_count(term[0]) + growth_leaf_count(term[1])

        def make_pure_descriptor(
            term, arg_depth, with_mod3, arity_cap, nested_arg_arity
        ):
            head, args = spine(term)
            arg_features = tuple(
                (
                    evaluate_term(arg),
                    min(4, len(spine(arg)[1])) if nested_arg_arity else None,
                )
                for arg in args[:arg_depth]
            )
            return (
                evaluate_term(term),
                growth_leaf_count(term) % 3 if with_mod3 else None,
                min(arity_cap, len(args)) if arity_cap is not None else None,
                arg_features,
            )

        for label, arg_depth, with_mod3, arity_cap, nested_arg_arity in feature_sets:
            start = make_pure_descriptor(
                "S", arg_depth, with_mod3, arity_cap, nested_arg_arity
            )

            def combine_descriptor(left, right):
                lsummary, lresidue, larity, largs = left
                rsummary, rresidue, rarity, _rargs = right
                args = largs
                if len(args) < arg_depth:
                    args = args + (
                        (rsummary, rarity) if nested_arg_arity else rsummary,
                    )
                return (
                    app(lsummary, rsummary),
                    ((lresidue + rresidue) % 3)
                    if with_mod3 else None,
                    min(arity_cap, larity + 1)
                    if arity_cap is not None else None,
                    args,
                )

            reached = {start}
            work = deque([start])
            complete = True
            while work:
                current = work.popleft()
                for other in tuple(reached):
                    for result in (
                        combine_descriptor(current, other),
                        combine_descriptor(other, current),
                    ):
                        if result not in reached:
                            reached.add(result)
                            work.append(result)
                            if len(reached) > descriptor_cap:
                                complete = False
                                work.clear()
                                break
                    if not complete:
                        break
            print(
                f"descriptor_growth_{label}={len(reached)} "
                f"complete={complete} cap={descriptor_cap}"
            )

    if "--arg1-context-check" in sys.argv or \
       "--arg1-arity4-context-check" in sys.argv or \
       "--arg1-nested-arity4-context-check" in sys.argv or \
       "--nested-arity-pump-check" in sys.argv or \
       "--arg1-mod2-context-check" in sys.argv or \
       "--arg1-mod2-pump-check" in sys.argv:
        descriptor_cap = 512
        arg1_arity_cap = 4 if (
            "--arg1-arity4-context-check" in sys.argv or
            "--arg1-nested-arity4-context-check" in sys.argv or
            "--nested-arity-pump-check" in sys.argv
        ) else None
        arg1_first_arity_cap = (
            4 if (
                "--arg1-nested-arity4-context-check" in sys.argv or
                "--nested-arity-pump-check" in sys.argv
            ) else None
        )
        arg1_residue_modulus = (
            2 if (
                "--arg1-mod2-context-check" in sys.argv or
                "--arg1-mod2-pump-check" in sys.argv
            ) else None
        )

        def arg1_leaf_count(term):
            if isinstance(term, str):
                return 1
            return arg1_leaf_count(term[0]) + arg1_leaf_count(term[1])

        def arg1_descriptor(term):
            _head, args = spine(term)
            return (
                evaluate_term(term),
                evaluate_term(args[0]) if args else None,
                min(arg1_arity_cap, len(args))
                if arg1_arity_cap is not None else None,
                min(arg1_first_arity_cap, len(spine(args[0])[1]))
                if arg1_first_arity_cap is not None and args else None,
                arg1_leaf_count(term) % arg1_residue_modulus
                if arg1_residue_modulus is not None else None,
            )

        def arg1_app(left, right):
            (left_summary, left_arg1, left_arity, left_arg1_arity,
             left_residue) = left
            (right_summary, _right_arg1, right_arity, _right_arg1_arity,
             right_residue) = right
            result = (
                app(left_summary, right_summary),
                left_arg1 if left_arg1 is not None else right_summary,
                min(arg1_arity_cap, left_arity + 1)
                if arg1_arity_cap is not None else None,
            )
            if arg1_first_arity_cap is None:
                first_arity = None
            else:
                first_arity = (
                    left_arg1_arity if left_arg1 is not None else right_arity
                )
            residue = (
                (left_residue + right_residue) % arg1_residue_modulus
                if arg1_residue_modulus is not None else None
            )
            return result + (first_arity, residue)

        pure_arg1 = {arg1_descriptor("S")}
        pure_arg1_terms = {arg1_descriptor("S"): "S"}
        work = deque(pure_arg1)
        pure_complete = True
        while work:
            current = work.popleft()
            for other in tuple(pure_arg1):
                for result in (
                    arg1_app(current, other),
                    arg1_app(other, current),
                ):
                    if result not in pure_arg1:
                        pure_arg1.add(result)
                        left_term = pure_arg1_terms[current]
                        right_term = pure_arg1_terms[other]
                        if result == arg1_app(current, other):
                            pure_arg1_terms[result] = (left_term, right_term)
                        else:
                            pure_arg1_terms[result] = (right_term, left_term)
                        work.append(result)
                        if len(pure_arg1) > descriptor_cap:
                            pure_complete = False
                            work.clear()
                            break
                if not pure_complete:
                    break
        print(
            f"arg1_pure_descriptors={len(pure_arg1)} "
            f"complete={pure_complete} cap={descriptor_cap}"
        )

        if pure_complete:
            seed_arg1 = arg1_descriptor(context_term)
            seed_context_arg1 = {seed_arg1}
            seed_context_terms = {seed_arg1: context_term}
            work = deque([seed_arg1])
            seed_complete = True
            while work:
                current = work.popleft()
                for sibling in pure_arg1:
                    for result in (
                        arg1_app(current, sibling),
                        arg1_app(sibling, current),
                    ):
                        if result not in seed_context_arg1:
                            seed_context_arg1.add(result)
                            if result == arg1_app(current, sibling):
                                seed_context_terms[result] = (
                                    seed_context_terms[current],
                                    pure_arg1_terms[sibling],
                                )
                            else:
                                seed_context_terms[result] = (
                                    pure_arg1_terms[sibling],
                                    seed_context_terms[current],
                                )
                            work.append(result)
                            if len(seed_context_arg1) > descriptor_cap:
                                seed_complete = False
                                work.clear()
                                break
                    if not seed_complete:
                        break
            print(
                f"arg1_seed_context_descriptors={len(seed_context_arg1)} "
                f"complete={seed_complete} cap={descriptor_cap}"
            )

            edge0 = (arg1_descriptor(source_term), arg1_descriptor(target_term))
            lifted_arg1_edges = {edge0}
            lifted_arg1_terms = {edge0: (source_term, target_term)}
            work = deque([edge0])
            edge_complete = True
            while work:
                src, dst = work.popleft()
                for sibling in pure_arg1:
                    for result in (
                        (arg1_app(src, sibling), arg1_app(dst, sibling)),
                        (arg1_app(sibling, src), arg1_app(sibling, dst)),
                    ):
                        if result not in lifted_arg1_edges:
                            lifted_arg1_edges.add(result)
                            src_term, dst_term = lifted_arg1_terms[(src, dst)]
                            if result == (
                                arg1_app(src, sibling), arg1_app(dst, sibling)
                            ):
                                lifted_arg1_terms[result] = (
                                    (src_term, pure_arg1_terms[sibling]),
                                    (dst_term, pure_arg1_terms[sibling]),
                                )
                            else:
                                lifted_arg1_terms[result] = (
                                    (pure_arg1_terms[sibling], src_term),
                                    (pure_arg1_terms[sibling], dst_term),
                                )
                            work.append(result)
                            if len(lifted_arg1_edges) > descriptor_cap:
                                edge_complete = False
                                work.clear()
                                break
                    if not edge_complete:
                        break
            matches = [
                (src, dst) for src, dst in lifted_arg1_edges
                if src in seed_context_arg1
                and all(accepted_g(q) for q in marked_states(dst[0]))
            ]
            print(
                f"arg1_lifted_edge_descriptors={len(lifted_arg1_edges)} "
                f"complete={edge_complete} cap={descriptor_cap}"
            )
            print(f"arg1_accepted_seed_context_matches={len(matches)}")
            if matches:
                print(f"first_arg1_match={matches[0]}")

                def root_contract(term):
                    head, args = spine(term)
                    if head != "S" or len(args) < 3:
                        return None
                    result = ((args[0], args[2]), (args[1], args[2]))
                    for extra in args[3:]:
                        result = (result, extra)
                    return result

                def strict_lo_step(term):
                    contracted = root_contract(term)
                    if contracted is not None:
                        return contracted, "root"
                    if isinstance(term, str):
                        return None, None
                    next_left, address = strict_lo_step(term[0])
                    if address is not None:
                        return (next_left, term[1]), "L" + address
                    next_right, address = strict_lo_step(term[1])
                    if address is not None:
                        return (term[0], next_right), "R" + address
                    return None, None

                concrete_lo = None
                for edge in matches:
                    edge_source, edge_target = lifted_arg1_terms[edge]
                    next_term, address = strict_lo_step(edge_source)
                    if next_term == edge_target:
                        concrete_lo = (edge, edge_source, edge_target, address)
                        break
                if concrete_lo is None:
                    print("arg1_concrete_strict_LO_witness=none_in_retained_representatives")
                else:
                    edge, edge_source, edge_target, address = concrete_lo
                    context_representative = seed_context_terms[edge[0]]
                    if arg1_descriptor(context_representative) != edge[0]:
                        raise SystemExit("arg1 seed-context representative mismatch")
                    if arg1_descriptor(edge_source) != edge[0] or \
                       arg1_descriptor(edge_target) != edge[1]:
                        raise SystemExit("arg1 edge representative mismatch")
                    target_marks = [
                        (q, g_projection[q], accepted_g(q))
                        for q in marked_states(edge[1][0])
                    ]
                    if not target_marks or not all(row[2] for row in target_marks):
                        raise SystemExit("arg1 target is not all-marked G-accepted")
                    print(
                        "arg1_witness_leaf_counts="
                        f"{(arg1_leaf_count(edge_source), arg1_leaf_count(edge_target), arg1_leaf_count(context_representative))}"
                    )
                    print(
                        "arg1_concrete_strict_LO_witness="
                        f"address:{address} source_descriptor:{edge[0]} "
                        f"target_descriptor:{edge[1]}"
                    )
                    print(f"arg1_target_marked_G={target_marks}")
                    print(f"arg1_matching_seed_context={render(context_representative)}")
                    print(f"arg1_LO_source={render(edge_source)}")
                    print(f"arg1_LO_target={render(edge_target)}")

                if "--nested-arity-pump-check" in sys.argv or \
                   "--arg1-mod2-pump-check" in sys.argv:
                    _edge, pump_source, pump_target, base_address = concrete_lo
                    pump_context = context_representative

                    def pump_leaf_count(term):
                        if isinstance(term, str):
                            return 1
                        return pump_leaf_count(term[0]) + pump_leaf_count(term[1])

                    leaf_counts = (
                        pump_leaf_count(pump_source),
                        pump_leaf_count(pump_target),
                        pump_leaf_count(pump_context),
                    )
                    print(f"nested_arity_pump_leaf_counts={leaf_counts}")
                    print(
                        "nested_arity_pump_leaf_residues="
                        f"{[(modulus, tuple(n % modulus for n in leaf_counts)) for modulus in (2, 3, 5, 7)]}"
                    )
                    seen = {}
                    target_orbit = []
                    source_descriptor_orbit = []
                    pump_complete = True
                    for k in range(260):
                        source_sig = arg1_descriptor(pump_source)
                        context_sig = arg1_descriptor(pump_context)
                        target_sig = arg1_descriptor(pump_target)
                        if source_sig != context_sig:
                            raise SystemExit(
                                f"pumped source/context descriptor mismatch at {k}"
                            )
                        source_descriptor_orbit.append((k, source_sig))
                        target_state = target_sig[0]
                        if target_sig in seen:
                            cycle_start = seen[target_sig]
                            break
                        seen[target_sig] = k
                        marks = list(marked_states(target_state))
                        is_accepted = bool(marks) and all(
                            accepted_g(q) for q in marks
                        )
                        target_orbit.append((
                            k,
                            target_state,
                            [(q, g_projection[q], accepted_g(q)) for q in marks],
                            is_accepted,
                            target_sig,
                        ))
                        if k < 3:
                            next_term, address = strict_lo_step(pump_source)
                            if next_term != pump_target or \
                               address != ("R" * k + base_address):
                                raise SystemExit(
                                    f"left-S LO lift check failed at depth {k}"
                                )
                        pump_source = ("S", pump_source)
                        pump_target = ("S", pump_target)
                        pump_context = ("S", pump_context)
                    else:
                        pump_complete = False
                        cycle_start = 0
                    cycle = target_orbit[cycle_start:]
                    accepted_cycle = [entry for entry in cycle if entry[3]]
                    print(
                        "nested_arity_pump_target_orbit="
                        f"{target_orbit[:min(12, len(target_orbit))]}"
                    )
                    print(
                        "nested_arity_pump_source_descriptor_orbit="
                        f"{source_descriptor_orbit[:min(4, len(source_descriptor_orbit))]}"
                    )
                    print(
                        f"nested_arity_pump_cycle_start={cycle_start} "
                        f"period={len(cycle)} complete={pump_complete}"
                    )
                    print(
                        "nested_arity_pump_has_infinite_accepted_targets="
                        f"{bool(accepted_cycle)}"
                    )

    if "--arg1-q-mod3-check" in sys.argv or \
       "--arg1-q-mod3-root4-check" in sys.argv:
        # A smaller, size-aware interface than retaining the first argument's
        # entire marked state: retain only its ordinary Q value, optional root
        # arity capped at four, and leaf residue modulo three.
        cap = 512
        root_arity_cap = 4 if "--arg1-q-mod3-root4-check" in sys.argv else None

        def qmod3_descriptor(term):
            _head, args = spine(term)

            def leaves(node):
                return 1 if isinstance(node, str) else leaves(node[0]) + leaves(node[1])

            summary = evaluate_term(term)
            arg1_q = evaluate_term(args[0])[0] if args else None
            root_arity = min(root_arity_cap, len(args)) \
                if root_arity_cap is not None else None
            return summary, arg1_q, root_arity, leaves(term) % 3

        def qmod3_app(left, right):
            ls, la, arity, residue = left
            rs, _ra, _right_arity, right_residue = right
            arity = min(root_arity_cap, left[2] + 1) \
                if root_arity_cap is not None else None
            return (
                app(ls, rs),
                la if la is not None else rs[0],
                arity,
                (residue + right_residue) % 3,
            )

        pure0 = qmod3_descriptor("S")
        pure_descriptors = {pure0}
        pure_terms = {pure0: "S"}
        work = deque([pure0])
        pure_complete = True
        while work:
            current = work.popleft()
            for other in tuple(pure_descriptors):
                candidates = (
                    (qmod3_app(current, other), current, other),
                    (qmod3_app(other, current), other, current),
                )
                for result, left, right in candidates:
                    if result not in pure_descriptors:
                        pure_descriptors.add(result)
                        pure_terms[result] = (pure_terms[left], pure_terms[right])
                        work.append(result)
                        if len(pure_descriptors) > cap:
                            pure_complete = False
                            work.clear()
                            break
                if not pure_complete:
                    break
        print(
            f"qmod3_pure_descriptors={len(pure_descriptors)} "
            f"complete={pure_complete} cap={cap}"
        )

        if pure_complete:
            seed0 = qmod3_descriptor(context_term)
            seed_context = {seed0}
            seed_terms = {seed0: context_term}
            work = deque([seed0])
            seed_complete = True
            while work:
                current = work.popleft()
                for sibling in pure_descriptors:
                    candidates = (
                        (qmod3_app(current, sibling), True),
                        (qmod3_app(sibling, current), False),
                    )
                    for result, context_on_left in candidates:
                        if result not in seed_context:
                            seed_context.add(result)
                            if context_on_left:
                                seed_terms[result] = (
                                    seed_terms[current], pure_terms[sibling]
                                )
                            else:
                                seed_terms[result] = (
                                    pure_terms[sibling], seed_terms[current]
                                )
                            work.append(result)
                            if len(seed_context) > cap:
                                seed_complete = False
                                work.clear()
                                break
                    if not seed_complete:
                        break
            print(
                f"qmod3_seed_context_descriptors={len(seed_context)} "
                f"complete={seed_complete} cap={cap}"
            )

            edge0 = (qmod3_descriptor(source_term), qmod3_descriptor(target_term))
            lifted = {edge0}
            lifted_terms = {edge0: (source_term, target_term)}
            work = deque([edge0])
            edge_complete = True
            while work:
                src, dst = work.popleft()
                for sibling in pure_descriptors:
                    candidates = (
                        (qmod3_app(src, sibling), qmod3_app(dst, sibling),
                         False, sibling),
                        (qmod3_app(sibling, src), qmod3_app(sibling, dst),
                         True, sibling),
                    )
                    for new_src, new_dst, on_left, sibling in candidates:
                        result = (new_src, new_dst)
                        if result not in lifted:
                            lifted.add(result)
                            old_source, old_target = lifted_terms[(src, dst)]
                            sibling_term = pure_terms[sibling]
                            if on_left:
                                lifted_terms[result] = (
                                    (sibling_term, old_source),
                                    (sibling_term, old_target),
                                )
                            else:
                                lifted_terms[result] = (
                                    (old_source, sibling_term),
                                    (old_target, sibling_term),
                                )
                            work.append(result)
                            if len(lifted) > cap:
                                edge_complete = False
                                work.clear()
                                break
                    if not edge_complete:
                        break
            matches = [
                pair for pair in lifted
                if pair[0] in seed_context
                and bool(list(marked_states(pair[1][0])))
                and all(accepted_g(q) for q in marked_states(pair[1][0]))
            ]
            print(
                f"qmod3_lifted_edge_descriptors={len(lifted)} "
                f"complete={edge_complete} cap={cap}"
            )
            print(f"qmod3_accepted_seed_context_matches={len(matches)}")
            print(f"qmod3_base_source_equals_context={edge0[0] == seed0}")
            if matches:
                pair = matches[0]
                src_term, dst_term = lifted_terms[pair]
                if qmod3_descriptor(src_term) != pair[0] or \
                   qmod3_descriptor(dst_term) != pair[1]:
                    raise SystemExit("qmod3 retained term representative mismatch")
                reduct, address = strict_lo_step(src_term)
                print(f"qmod3_first_match={pair}")
                print(f"qmod3_retained_LO_address={address}")
                print(f"qmod3_retained_LO_target_matches={reduct == dst_term}")
                print(f"qmod3_retained_source={render(src_term)}")
                print(f"qmod3_retained_target={render(dst_term)}")

    if "--g-only-firstarg-mod3-root4-check" in sys.argv:
        # Push the single-mark carrier through the checked Q -> G table
        # homomorphism before taking context closure. This retains exactly the
        # target G observation while avoiding irrelevant Q distinctions.
        cap = 512

        def project_summary(summary):
            q, mask = summary
            projected = 0
            while mask:
                bit = mask & -mask
                projected |= 1 << g_projection[bit.bit_length() - 1]
                mask ^= bit
            return g_projection[q], projected

        def g_image(mask, sibling, left):
            result = 0
            while mask:
                bit = mask & -mask
                state = bit.bit_length() - 1
                out = g_table[state][sibling] if left else g_table[sibling][state]
                result |= 1 << out
                mask ^= bit
            return result

        def g_app(left, right):
            ql, ml = left
            qr, mr = right
            return (
                g_table[ql][qr],
                g_image(ml, qr, True) | g_image(mr, ql, False),
            )

        def g_descriptor(term):
            _head, args = spine(term)

            def leaves(node):
                return 1 if isinstance(node, str) else leaves(node[0]) + leaves(node[1])

            summary = project_summary(evaluate_term(term))
            arg1_g = g_projection[evaluate_term(args[0])[0]] if args else None
            return summary, arg1_g, min(4, len(args)), leaves(term) % 3

        def g_descriptor_app(left, right):
            ls, la, arity, residue = left
            rs, _ra, _right_arity, right_residue = right
            return (
                g_app(ls, rs),
                la if la is not None else rs[0],
                min(4, arity + 1),
                (residue + right_residue) % 3,
            )

        pure0 = g_descriptor("S")
        pure_states_g = {pure0}
        pure_terms_g = {pure0: "S"}
        work = deque([pure0])
        pure_complete = True
        while work:
            current = work.popleft()
            for other in tuple(pure_states_g):
                for result, left, right in (
                    (g_descriptor_app(current, other), current, other),
                    (g_descriptor_app(other, current), other, current),
                ):
                    if result not in pure_states_g:
                        pure_states_g.add(result)
                        pure_terms_g[result] = (pure_terms_g[left], pure_terms_g[right])
                        work.append(result)
                        if len(pure_states_g) > cap:
                            pure_complete = False
                            work.clear()
                            break
                if not pure_complete:
                    break
        print(
            f"g_only_pure_descriptors={len(pure_states_g)} "
            f"complete={pure_complete} cap={cap}"
        )

        if pure_complete:
            seed0_g = g_descriptor(context_term)
            seed_context_g = {seed0_g}
            seed_terms_g = {seed0_g: context_term}
            work = deque([seed0_g])
            seed_complete_g = True
            while work:
                current = work.popleft()
                for sibling in pure_states_g:
                    for result, context_on_left in (
                        (g_descriptor_app(current, sibling), True),
                        (g_descriptor_app(sibling, current), False),
                    ):
                        if result not in seed_context_g:
                            seed_context_g.add(result)
                            if context_on_left:
                                seed_terms_g[result] = (
                                    seed_terms_g[current], pure_terms_g[sibling]
                                )
                            else:
                                seed_terms_g[result] = (
                                    pure_terms_g[sibling], seed_terms_g[current]
                                )
                            work.append(result)
                            if len(seed_context_g) > cap:
                                seed_complete_g = False
                                work.clear()
                                break
                    if not seed_complete_g:
                        break
            print(
                f"g_only_seed_context_descriptors={len(seed_context_g)} "
                f"complete={seed_complete_g} cap={cap}"
            )

            edge0_g = (g_descriptor(source_term), g_descriptor(target_term))
            lifted_g = {edge0_g}
            lifted_terms_g = {edge0_g: (source_term, target_term)}
            work = deque([edge0_g])
            edge_complete_g = True
            while work:
                src, dst = work.popleft()
                for sibling in pure_states_g:
                    for new_src, new_dst, on_left in (
                        (g_descriptor_app(src, sibling), g_descriptor_app(dst, sibling), False),
                        (g_descriptor_app(sibling, src), g_descriptor_app(sibling, dst), True),
                    ):
                        result = (new_src, new_dst)
                        if result not in lifted_g:
                            lifted_g.add(result)
                            old_source, old_target = lifted_terms_g[(src, dst)]
                            sibling_term = pure_terms_g[sibling]
                            lifted_terms_g[result] = (
                                (sibling_term, old_source) if on_left else (old_source, sibling_term),
                                (sibling_term, old_target) if on_left else (old_target, sibling_term),
                            )
                            work.append(result)
                            if len(lifted_g) > cap:
                                edge_complete_g = False
                                work.clear()
                                break
                    if not edge_complete_g:
                        break

            def all_g_accepting(summary):
                mask = summary[1]
                return mask != 0 and (mask & ~g_accept_mask) == 0

            matches_g = [
                pair for pair in lifted_g
                if pair[0] in seed_context_g and all_g_accepting(pair[1][0])
            ]

            def g_term_leaf_count(term):
                return 1 if isinstance(term, str) else (
                    g_term_leaf_count(term[0]) + g_term_leaf_count(term[1])
                )

            matches_g.sort(key=lambda pair: sum(
                g_term_leaf_count(term)
                for term in (
                    lifted_terms_g[pair][0], seed_terms_g[pair[0]],
                    lifted_terms_g[pair][1],
                )
            ))
            print(
                f"g_only_lifted_edge_descriptors={len(lifted_g)} "
                f"complete={edge_complete_g} cap={cap}"
            )
            print(f"g_only_accepted_seed_context_matches={len(matches_g)}")
            print(f"g_only_base_source_equals_context={edge0_g[0] == seed0_g}")
            if matches_g:
                pair = matches_g[0]
                src_term, dst_term = lifted_terms_g[pair]
                matching_context = seed_terms_g[pair[0]]
                if g_descriptor(src_term) != pair[0] or g_descriptor(dst_term) != pair[1]:
                    raise SystemExit("G-only retained representative mismatch")
                if g_descriptor(matching_context) != pair[0]:
                    raise SystemExit("G-only seed-context representative mismatch")

                def g_root_contract(term):
                    head, args = spine(term)
                    if head != "S" or len(args) < 3:
                        return None
                    result = ((args[0], args[2]), (args[1], args[2]))
                    for extra in args[3:]:
                        result = (result, extra)
                    return result

                def g_strict_lo_step(term):
                    contracted = g_root_contract(term)
                    if contracted is not None:
                        return contracted, "root"
                    if isinstance(term, str):
                        return None, None
                    next_left, address = g_strict_lo_step(term[0])
                    if address is not None:
                        return (next_left, term[1]), "L" + address
                    next_right, address = g_strict_lo_step(term[1])
                    if address is not None:
                        return (term[0], next_right), "R" + address
                    return None, None

                def g_all_direct_reducts(term, address=""):
                    contracted = g_root_contract(term)
                    if contracted is not None:
                        yield contracted, address or "root"
                    if isinstance(term, str):
                        return
                    for reduct, child_address in g_all_direct_reducts(term[0], address + "L"):
                        yield (reduct, term[1]), child_address
                    for reduct, child_address in g_all_direct_reducts(term[1], address + "R"):
                        yield (term[0], reduct), child_address

                context_reducts = [
                    (reduct, reduct_address)
                    for reduct, reduct_address in g_all_direct_reducts(matching_context)
                ]
                context_accepting_reducts = [
                    (reduct, reduct_address)
                    for reduct, reduct_address in context_reducts
                    if all_g_accepting(g_descriptor(reduct)[0])
                ]
                print(f"g_only_matching_context_direct_redexes={len(context_reducts)}")
                print(
                    "g_only_matching_context_direct_accepting_reducts="
                    f"{len(context_accepting_reducts)}"
                )
                if context_accepting_reducts:
                    reduct, reduct_address = context_accepting_reducts[0]
                    print(f"g_only_context_accepting_reduct_address={reduct_address}")
                    print(f"g_only_context_accepting_reduct={render(reduct)}")

                if "--g-only-context-bfs" in sys.argv or \
                   "--g-only-context-closure" in sys.argv:
                    state_cap = 1024
                    leaf_cap = 128
                    depth_cap = 8 if "--g-only-context-bfs" in sys.argv else None
                    queue = deque([(matching_context, ())])
                    seen_terms = {matching_context}
                    term_paths = {matching_context: ()}
                    found_path = None
                    expanded = 0
                    state_cap_hit = False
                    leaf_cap_hit = False
                    depth_cap_hit = False
                    while queue:
                        current, path = queue.popleft()
                        if all_g_accepting(g_descriptor(current)[0]):
                            found_path = (current, path)
                            break
                        if depth_cap is not None and len(path) >= depth_cap:
                            depth_cap_hit = True
                            continue
                        expanded += 1
                        for reduct, reduct_address in g_all_direct_reducts(current):
                            if g_term_leaf_count(reduct) > leaf_cap:
                                leaf_cap_hit = True
                                continue
                            if reduct in seen_terms:
                                continue
                            if len(seen_terms) >= state_cap:
                                state_cap_hit = True
                                queue.clear()
                                break
                            seen_terms.add(reduct)
                            new_path = path + (reduct_address,)
                            term_paths[reduct] = new_path
                            queue.append((reduct, new_path))
                        if state_cap_hit:
                            break
                    print(
                        f"g_only_context_search_seen={len(seen_terms)} "
                        f"expanded={expanded} caps=({state_cap},{leaf_cap},{depth_cap})"
                    )
                    print(
                        "g_only_context_search_cap_hits="
                        f"state:{state_cap_hit} leaf:{leaf_cap_hit} depth:{depth_cap_hit}"
                    )
                    if found_path is None:
                        print("g_only_context_search_accepting_path=none_within_completed_prefix")
                    else:
                        found_term, path = found_path
                        print(f"g_only_context_search_accepting_path={path}")
                        print(f"g_only_context_search_target={render(found_term)}")
                    if "--g-only-context-closure" in sys.argv:
                        complete_size_slice = not state_cap_hit and not queue
                        print(
                            "g_only_context_size_slice_complete="
                            f"{complete_size_slice} leaf_bound={leaf_cap}"
                        )
                    if "--g-only-context-one-step-frontier" in sys.argv:
                        frontier_edges = 0
                        frontier_hits = []
                        for parent in seen_terms:
                            for reduct, reduct_address in g_all_direct_reducts(parent):
                                frontier_edges += 1
                                if all_g_accepting(g_descriptor(reduct)[0]):
                                    frontier_hits.append(
                                        (parent, reduct, reduct_address)
                                    )
                        print(
                            f"g_only_context_one_step_frontier_edges={frontier_edges} "
                            f"hits={len(frontier_hits)}"
                        )
                        if frontier_hits:
                            parent, reduct, reduct_address = frontier_hits[0]
                            base_path = term_paths[parent] + (reduct_address,)

                            def contract_at(term, address):
                                if address in ("", "root"):
                                    result = g_root_contract(term)
                                    if result is None:
                                        raise SystemExit("frontier path root is not a redex")
                                    return result
                                if isinstance(term, str):
                                    raise SystemExit("frontier path enters a leaf")
                                direction, rest = address[0], address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid frontier redex address")

                            replay = matching_context
                            for path_address in base_path:
                                replay = contract_at(replay, path_address)
                            if replay != reduct or not all_g_accepting(
                                g_descriptor(replay)[0]
                            ):
                                raise SystemExit("frontier witness replay failed")
                            print(f"g_only_context_frontier_path={base_path}")
                            print(f"g_only_context_frontier_target_leaves={g_term_leaf_count(reduct)}")
                            print(f"g_only_context_frontier_target={render(reduct)}")
                    if "--g-only-context-boundary-two-step" in sys.argv:
                        boundary_cap = 1024
                        boundary_terms = {}
                        boundary_edges = 0
                        boundary_hits = []
                        boundary_cap_hit = False
                        for parent in seen_terms:
                            for outside, first_address in g_all_direct_reducts(parent):
                                if g_term_leaf_count(outside) <= leaf_cap:
                                    continue
                                if outside not in boundary_terms:
                                    if len(boundary_terms) >= boundary_cap:
                                        boundary_cap_hit = True
                                        break
                                    boundary_terms[outside] = (
                                        parent, first_address
                                    )
                                else:
                                    continue
                                for endpoint, second_address in g_all_direct_reducts(outside):
                                    boundary_edges += 1
                                    if all_g_accepting(g_descriptor(endpoint)[0]):
                                        boundary_hits.append(
                                            (outside, endpoint, second_address)
                                        )
                                        break
                                if boundary_hits:
                                    break
                            if boundary_cap_hit or boundary_hits:
                                break
                        print(
                            f"g_only_context_boundary_terms={len(boundary_terms)} "
                            f"edges={boundary_edges} cap={boundary_cap} "
                            f"cap_hit={boundary_cap_hit}"
                        )
                        if boundary_hits:
                            outside, endpoint, second_address = boundary_hits[0]
                            parent, first_address = boundary_terms[outside]
                            path = term_paths[parent] + (
                                first_address, second_address
                            )

                            def contract_at(term, address):
                                if address in ("", "root"):
                                    result = g_root_contract(term)
                                    if result is None:
                                        raise SystemExit("boundary witness root is not a redex")
                                    return result
                                if isinstance(term, str):
                                    raise SystemExit("boundary witness address enters a leaf")
                                direction, rest = address[0], address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid boundary witness address")

                            replay = matching_context
                            for path_address in path:
                                replay = contract_at(replay, path_address)
                            if replay != endpoint or not all_g_accepting(
                                g_descriptor(replay)[0]
                            ):
                                raise SystemExit("boundary witness replay failed")
                            print(f"g_only_context_boundary_path={path}")
                            print(f"g_only_context_boundary_leaves={g_term_leaf_count(outside)}")
                            print(f"g_only_context_boundary_target_leaves={g_term_leaf_count(endpoint)}")
                            print(f"g_only_context_boundary_target={render(endpoint)}")
                        elif complete_size_slice and not boundary_cap_hit:
                            print(
                                "g_only_context_boundary_two_step_complete="
                                "no accepted target after first over-bound step"
                            )
                    if "--g-only-context-boundary-three-step" in sys.argv:
                        first_boundary_cap = 1024
                        next_layer_cap = 1024
                        first_boundary = {}
                        next_layer = {}
                        next_edges = 0
                        next_hits = []
                        first_boundary_cap_hit = False
                        next_layer_cap_hit = False
                        for parent in seen_terms:
                            for outside, first_address in g_all_direct_reducts(parent):
                                if g_term_leaf_count(outside) <= leaf_cap:
                                    continue
                                if outside not in first_boundary:
                                    if len(first_boundary) >= first_boundary_cap:
                                        first_boundary_cap_hit = True
                                        break
                                    first_boundary[outside] = (parent, first_address)
                            if first_boundary_cap_hit:
                                break
                        if not first_boundary_cap_hit:
                            for outside, (parent, first_address) in first_boundary.items():
                                for middle, second_address in g_all_direct_reducts(outside):
                                    if middle not in next_layer:
                                        if len(next_layer) >= next_layer_cap:
                                            next_layer_cap_hit = True
                                            break
                                        next_layer[middle] = (
                                            outside, parent, first_address,
                                            second_address,
                                        )
                                    else:
                                        continue
                                    for endpoint, third_address in g_all_direct_reducts(middle):
                                        next_edges += 1
                                        if all_g_accepting(g_descriptor(endpoint)[0]):
                                            next_hits.append(
                                                (middle, endpoint, third_address)
                                            )
                                            break
                                    if next_hits or next_layer_cap_hit:
                                        break
                                if next_hits or next_layer_cap_hit:
                                    break
                        print(
                            f"g_only_context_boundary_first_terms={len(first_boundary)} "
                            f"first_cap_hit={first_boundary_cap_hit} "
                            f"next_terms={len(next_layer)} "
                            f"next_edges={next_edges} "
                            f"next_cap_hit={next_layer_cap_hit}"
                        )
                        if next_hits:
                            middle, endpoint, third_address = next_hits[0]
                            outside, parent, first_address, second_address = next_layer[middle]
                            path = term_paths[parent] + (
                                first_address, second_address, third_address
                            )

                            def contract_at(term, address):
                                if address in ("", "root"):
                                    result = g_root_contract(term)
                                    if result is None:
                                        raise SystemExit("three-step witness root is not a redex")
                                    return result
                                if isinstance(term, str):
                                    raise SystemExit("three-step witness address enters a leaf")
                                direction, rest = address[0], address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid three-step witness address")

                            replay = matching_context
                            for path_address in path:
                                replay = contract_at(replay, path_address)
                            if replay != endpoint or not all_g_accepting(
                                g_descriptor(replay)[0]
                            ):
                                raise SystemExit("three-step witness replay failed")
                            print(f"g_only_context_boundary_path={path}")
                            print(f"g_only_context_boundary_leaves={g_term_leaf_count(outside)}")
                            print(f"g_only_context_boundary_target_leaves={g_term_leaf_count(endpoint)}")
                            print(f"g_only_context_boundary_target={render(endpoint)}")
                        elif complete_size_slice and not first_boundary_cap_hit and \
                             not next_layer_cap_hit:
                            print(
                                "g_only_context_boundary_three_step_complete="
                                "no accepted target within two steps after first over-bound term"
                            )
                    if "--g-only-context-boundary-summary-three-step" in sys.argv:
                        @lru_cache(maxsize=2048)
                        def g_one_step_summary(term):
                            """Exact set of G single-origin summaries after one contraction."""
                            if term == "S":
                                return (g_descriptor(term)[0], (0,), frozenset())
                            if term == "h":
                                return (g_descriptor(term)[0], (4,), frozenset())
                            left_state, left_head, left_outcomes = g_one_step_summary(term[0])
                            right_state, _right_head, right_outcomes = g_one_step_summary(term[1])
                            state = g_app(left_state, right_state)
                            outcomes = {
                                g_app(outcome, right_state)
                                for outcome in left_outcomes
                            }
                            outcomes.update(
                                g_app(left_state, outcome)
                                for outcome in right_outcomes
                            )
                            if left_head[0] == 0:
                                head = (1, right_state)
                            elif left_head[0] == 1:
                                head = (2, left_head[1], right_state)
                            elif left_head[0] == 2:
                                x_state, y_state = left_head[1], left_head[2]
                                root_target = g_app(
                                    g_app(x_state, right_state),
                                    g_app(y_state, right_state),
                                )
                                outcomes.add(root_target)
                                head = (3, root_target)
                            elif left_head[0] == 3:
                                root_target = g_app(left_head[1], right_state)
                                outcomes.add(root_target)
                                head = (3, root_target)
                            else:
                                head = (4,)
                            return (state, head, frozenset(outcomes))

                        first_boundary = {}
                        for parent in seen_terms:
                            for outside, first_address in g_all_direct_reducts(parent):
                                if g_term_leaf_count(outside) > leaf_cap:
                                    first_boundary.setdefault(
                                        outside, (parent, first_address)
                                    )
                        validation_terms = 0
                        validation_edges = 0
                        for term in tuple(seen_terms) + tuple(first_boundary):
                            explicit = set()
                            for reduct, _address in g_all_direct_reducts(term):
                                explicit.add(g_descriptor(reduct)[0])
                                validation_edges += 1
                            if explicit != set(g_one_step_summary(term)[2]):
                                raise SystemExit(
                                    "single-origin one-step summary disagrees with exact reducts"
                                )
                            validation_terms += 1

                        middle_occurrences = 0
                        summarized_terms = 0
                        summary_hit = None
                        for outside, (parent, first_address) in first_boundary.items():
                            for middle, second_address in g_all_direct_reducts(outside):
                                middle_occurrences += 1
                                outcomes = g_one_step_summary(middle)[2]
                                summarized_terms += 1
                                if any(all_g_accepting(outcome) for outcome in outcomes):
                                    for endpoint, third_address in g_all_direct_reducts(middle):
                                        if all_g_accepting(g_descriptor(endpoint)[0]):
                                            summary_hit = (
                                                parent, first_address, second_address,
                                                third_address, outside, endpoint,
                                            )
                                            break
                                    if summary_hit is None:
                                        raise SystemExit(
                                            "summary predicted an accepted reduct but none replayed"
                                        )
                                    break
                            if summary_hit is not None:
                                break
                        print(
                            f"g_only_context_boundary_summary_validation_terms={validation_terms} "
                            f"edges={validation_edges} exact=True"
                        )
                        print(
                            f"g_only_context_boundary_summary_middle_occurrences={middle_occurrences} "
                            f"summarized_terms={summarized_terms} "
                            f"memo={g_one_step_summary.cache_info()}"
                        )
                        if summary_hit is None and complete_size_slice:
                            print(
                                "g_only_context_boundary_summary_three_step_complete="
                                "no accepted target within two contractions after first over-bound term"
                            )
                        else:
                            parent, first_address, second_address, third_address, outside, endpoint = summary_hit
                            path = term_paths[parent] + (
                                first_address, second_address, third_address
                            )

                            def contract_at(term, address):
                                if address in ("", "root"):
                                    result = g_root_contract(term)
                                    if result is None:
                                        raise SystemExit("summary witness root is not a redex")
                                    return result
                                if isinstance(term, str):
                                    raise SystemExit("summary witness address enters a leaf")
                                direction, rest = address[0], address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid summary witness address")

                            replay = matching_context
                            for path_address in path:
                                replay = contract_at(replay, path_address)
                            if replay != endpoint or not all_g_accepting(
                                g_descriptor(replay)[0]
                            ):
                                raise SystemExit("summary witness replay failed")
                            print(f"g_only_context_boundary_summary_path={path}")
                            print(f"g_only_context_boundary_summary_first_exit_leaves={g_term_leaf_count(outside)}")
                            print(f"g_only_context_boundary_summary_target_leaves={g_term_leaf_count(endpoint)}")
                            print(f"g_only_context_boundary_summary_target={render(endpoint)}")
                    if "--g-only-context-wrapper-two-step" in sys.argv:
                        if "--g-only-context-boundary-summary-three-step" not in sys.argv:
                            raise SystemExit(
                                "wrapper two-step mode requires the marked-G summary mode"
                            )
                        g_s_summary = g_descriptor("S")[0]
                        max_wrapper = max(
                            leaf_cap - g_term_leaf_count(term)
                            for term in seen_terms
                        )
                        reducts_by_source = {}
                        one_step_terms = set()
                        for source_term in seen_terms:
                            reducts = {}
                            for reduct, address in g_all_direct_reducts(source_term):
                                reducts.setdefault(reduct, address)
                                one_step_terms.add(reduct)
                            reducts_by_source[source_term] = reducts

                        second_step_wrapper_masks = {}
                        for first_reduct in one_step_terms:
                            accepted_wrapper_mask = 0
                            for outcome in g_one_step_summary(first_reduct)[2]:
                                wrapped_outcome = outcome
                                for wrapper_count in range(max_wrapper + 1):
                                    if all_g_accepting(wrapped_outcome):
                                        accepted_wrapper_mask |= 1 << wrapper_count
                                    wrapped_outcome = g_app(
                                        g_s_summary, wrapped_outcome
                                    )
                            second_step_wrapper_masks[first_reduct] = (
                                accepted_wrapper_mask
                            )

                        wrapped_sources = 0
                        wrapped_first_edges = 0
                        wrapper_two_step_hit = None
                        for source_term, first_reducts in reducts_by_source.items():
                            source_max_wrapper = leaf_cap - g_term_leaf_count(source_term)
                            possible_wrapper_mask = 0
                            for first_reduct in first_reducts:
                                possible_wrapper_mask |= second_step_wrapper_masks[
                                    first_reduct
                                ]
                                wrapped_first_edges += source_max_wrapper + 1
                            for wrapper_count in range(source_max_wrapper + 1):
                                wrapped_sources += 1
                                if possible_wrapper_mask & (1 << wrapper_count):
                                    wrapper_two_step_hit = (
                                        source_term, wrapper_count, first_reducts
                                    )
                                    break
                            if wrapper_two_step_hit is not None:
                                break
                        print(
                            f"g_only_context_wrapper_two_step_sources={wrapped_sources} "
                            f"first_edge_cases={wrapped_first_edges} "
                            f"unique_first_reducts={len(one_step_terms)} "
                            f"hit={wrapper_two_step_hit is not None}"
                        )
                        if complete_size_slice and wrapper_two_step_hit is None:
                            print(
                                "g_only_context_wrapper_two_step_complete="
                                "no accepted target in two contractions from any wrapped in-slice state"
                            )
                        if wrapper_two_step_hit is not None:
                            source_term, wrapper_count, first_reducts = wrapper_two_step_hit
                            wrapper_bit = 1 << wrapper_count
                            chosen = None
                            for first_reduct, first_address in first_reducts.items():
                                if not (
                                    second_step_wrapper_masks[first_reduct]
                                    & wrapper_bit
                                ):
                                    continue
                                for second_reduct, second_address in g_all_direct_reducts(first_reduct):
                                    state = g_descriptor(second_reduct)[0]
                                    for _ in range(wrapper_count):
                                        state = g_app(g_s_summary, state)
                                    if all_g_accepting(state):
                                        chosen = (
                                            first_reduct, first_address,
                                            second_reduct, second_address,
                                        )
                                        break
                                if chosen is not None:
                                    break
                            if chosen is None:
                                raise SystemExit("wrapper summary hit did not reconstruct")
                            first_reduct, first_address, endpoint, second_address = chosen
                            base_path = term_paths[source_term]
                            path = tuple("R" * wrapper_count + address for address in base_path) + (
                                "R" * wrapper_count + first_address,
                                "R" * wrapper_count + second_address,
                            )

                            def contract_at(term, address):
                                if address in ("", "root"):
                                    result = g_root_contract(term)
                                    if result is None:
                                        raise SystemExit("wrapper two-step witness is not a redex")
                                    return result
                                if isinstance(term, str):
                                    raise SystemExit("wrapper two-step witness enters a leaf")
                                direction, rest = address[0], address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid wrapper two-step address")

                            replay = matching_context
                            for base_address in base_path:
                                replay = contract_at(replay, base_address)
                            if replay != source_term:
                                raise SystemExit("wrapper two-step base path failed")
                            wrapped = matching_context
                            for _ in range(wrapper_count):
                                wrapped = ("S", wrapped)
                            for address in path:
                                wrapped = contract_at(wrapped, address)
                            expected = endpoint
                            for _ in range(wrapper_count):
                                expected = ("S", expected)
                            if wrapped != expected:
                                raise SystemExit("wrapper two-step endpoint replay failed")
                            if not all_g_accepting(g_descriptor(wrapped)[0]):
                                raise SystemExit("wrapper two-step target is not accepted")
                            print(f"g_only_context_wrapper_two_step_k={wrapper_count}")
                            print(f"g_only_context_wrapper_two_step_path={path}")
                            print(f"g_only_context_wrapper_two_step_target={render(wrapped)}")
                    if "--g-only-context-wrapper-three-step" in sys.argv:
                        if "--g-only-context-wrapper-two-step" not in sys.argv:
                            raise SystemExit(
                                "wrapper three-step mode requires wrapper two-step mode"
                            )
                        g_s_summary = g_descriptor("S")[0]
                        max_wrapper = max(
                            leaf_cap - g_term_leaf_count(term)
                            for term in seen_terms
                        )
                        wrapper_acceptance_masks = {}

                        def accepting_wrapper_mask(summary):
                            if summary not in wrapper_acceptance_masks:
                                current = summary
                                accepted_counts = 0
                                for wrapper_count in range(max_wrapper + 1):
                                    if all_g_accepting(current):
                                        accepted_counts |= 1 << wrapper_count
                                    current = g_app(g_s_summary, current)
                                wrapper_acceptance_masks[summary] = accepted_counts
                            return wrapper_acceptance_masks[summary]

                        three_step_masks = {}
                        third_step_middle_occurrences = 0
                        third_step_outcome_summaries = 0
                        for first_reduct in one_step_terms:
                            accepted_counts = 0
                            for middle, _second_address in g_all_direct_reducts(first_reduct):
                                third_step_middle_occurrences += 1
                                outcomes = g_one_step_summary(middle)[2]
                                third_step_outcome_summaries += len(outcomes)
                                for outcome in outcomes:
                                    accepted_counts |= accepting_wrapper_mask(outcome)
                            three_step_masks[first_reduct] = accepted_counts

                        wrapped_three_step_sources = 0
                        wrapped_two_edge_cases = 0
                        wrapper_three_step_hit = None
                        for source_term, first_reducts in reducts_by_source.items():
                            source_max_wrapper = leaf_cap - g_term_leaf_count(source_term)
                            accepted_counts = 0
                            for first_reduct in first_reducts:
                                accepted_counts |= three_step_masks[first_reduct]
                                wrapped_two_edge_cases += source_max_wrapper + 1
                            for wrapper_count in range(source_max_wrapper + 1):
                                wrapped_three_step_sources += 1
                                if accepted_counts & (1 << wrapper_count):
                                    wrapper_three_step_hit = (
                                        source_term, wrapper_count, first_reducts
                                    )
                                    break
                            if wrapper_three_step_hit is not None:
                                break
                        print(
                            f"g_only_context_wrapper_three_step_sources={wrapped_three_step_sources} "
                            f"two_edge_cases={wrapped_two_edge_cases} "
                            f"unique_first_reducts={len(one_step_terms)} "
                            f"middle_occurrences={third_step_middle_occurrences} "
                            f"outcome_summaries={third_step_outcome_summaries} "
                            f"wrapper_orbits={len(wrapper_acceptance_masks)} "
                            f"hit={wrapper_three_step_hit is not None} "
                            f"memo={g_one_step_summary.cache_info()}"
                        )
                        print(
                            "g_only_context_wrapper_three_step_outcome_orbits="
                            f"{sorted(wrapper_acceptance_masks.items())}"
                        )
                        if complete_size_slice and wrapper_three_step_hit is None:
                            print(
                                "g_only_context_wrapper_three_step_complete="
                                "no accepted target in three contractions from any wrapped in-slice state"
                            )
                        if wrapper_three_step_hit is not None:
                            source_term, wrapper_count, first_reducts = wrapper_three_step_hit
                            wrapper_bit = 1 << wrapper_count
                            witness = None
                            for first_reduct, first_address in first_reducts.items():
                                if not (three_step_masks[first_reduct] & wrapper_bit):
                                    continue
                                for middle, second_address in g_all_direct_reducts(first_reduct):
                                    for outcome in g_one_step_summary(middle)[2]:
                                        if not (accepting_wrapper_mask(outcome) & wrapper_bit):
                                            continue
                                        for endpoint, third_address in g_all_direct_reducts(middle):
                                            state = g_descriptor(endpoint)[0]
                                            for _ in range(wrapper_count):
                                                state = g_app(g_s_summary, state)
                                            if all_g_accepting(state):
                                                witness = (
                                                    first_address, second_address,
                                                    third_address, endpoint,
                                                )
                                                break
                                        if witness is not None:
                                            break
                                    if witness is not None:
                                        break
                                if witness is not None:
                                    break
                            if witness is None:
                                raise SystemExit("wrapper three-step hit did not reconstruct")
                            first_address, second_address, third_address, endpoint = witness
                            base_path = term_paths[source_term]
                            path = tuple("R" * wrapper_count + address for address in base_path) + tuple(
                                "R" * wrapper_count + address
                                for address in (first_address, second_address, third_address)
                            )

                            def contract_at(term, address):
                                if address in ("", "root"):
                                    result = g_root_contract(term)
                                    if result is None:
                                        raise SystemExit("wrapper three-step witness is not a redex")
                                    return result
                                if isinstance(term, str):
                                    raise SystemExit("wrapper three-step witness enters a leaf")
                                direction, rest = address[0], address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid wrapper three-step address")

                            replay = matching_context
                            for base_address in base_path:
                                replay = contract_at(replay, base_address)
                            if replay != source_term:
                                raise SystemExit("wrapper three-step base path failed")
                            wrapped = matching_context
                            for _ in range(wrapper_count):
                                wrapped = ("S", wrapped)
                            for address in path:
                                wrapped = contract_at(wrapped, address)
                            expected = endpoint
                            for _ in range(wrapper_count):
                                expected = ("S", expected)
                            if wrapped != expected or not all_g_accepting(
                                g_descriptor(wrapped)[0]
                            ):
                                raise SystemExit("wrapper three-step target failed replay")
                            print(f"g_only_context_wrapper_three_step_k={wrapper_count}")
                            print(f"g_only_context_wrapper_three_step_path={path}")
                            print(f"g_only_context_wrapper_three_step_target={render(wrapped)}")
                    if "--g-only-context-wrapper-boundary-three-after-crossing" in sys.argv:
                        if "--g-only-context-wrapper-three-step" not in sys.argv:
                            raise SystemExit(
                                "boundary-after-crossing mode requires wrapper three-step mode"
                            )
                        boundary_cases = {}
                        for source_term, first_reducts in reducts_by_source.items():
                            source_max_wrapper = leaf_cap - g_term_leaf_count(source_term)
                            for outside, first_address in first_reducts.items():
                                first_crossing_wrapper = max(
                                    0, leaf_cap + 1 - g_term_leaf_count(outside)
                                )
                                for wrapper_count in range(
                                    first_crossing_wrapper, source_max_wrapper + 1
                                ):
                                    boundary_cases.setdefault(
                                        (outside, wrapper_count),
                                        (source_term, first_address),
                                    )

                        print(
                            "g_only_context_wrapper_boundary_three_after_crossing_"
                            f"cases={len(boundary_cases)} "
                            f"unique_boundary_terms={len({term for term, _ in boundary_cases})}"
                        )
                        boundary_acceptance_masks = {}
                        three_after_middle_occurrences = 0
                        three_after_third_occurrences = 0
                        three_after_outcome_summaries = 0
                        boundary_three_after_hit = None
                        for outside in {term for term, _ in boundary_cases}:
                            accepted_counts = 0
                            for middle, _second_address in g_all_direct_reducts(outside):
                                three_after_middle_occurrences += 1
                                for third, _third_address in g_all_direct_reducts(middle):
                                    three_after_third_occurrences += 1
                                    outcomes = g_one_step_summary(third)[2]
                                    three_after_outcome_summaries += len(outcomes)
                                    for outcome in outcomes:
                                        accepted_counts |= accepting_wrapper_mask(outcome)
                            boundary_acceptance_masks[outside] = accepted_counts
                        for (outside, wrapper_count), _origin in boundary_cases.items():
                            if boundary_acceptance_masks[outside] & (1 << wrapper_count):
                                boundary_three_after_hit = (outside, wrapper_count)
                                break

                        print(
                            "g_only_context_wrapper_boundary_three_after_crossing_"
                            f"unique_boundary_summaries={len(boundary_acceptance_masks)} "
                            f"middle_occurrences={three_after_middle_occurrences} "
                            f"third_occurrences={three_after_third_occurrences} "
                            f"outcome_summaries={three_after_outcome_summaries} "
                            f"hit={boundary_three_after_hit is not None} "
                            f"memo={g_one_step_summary.cache_info()}"
                        )
                        if complete_size_slice and boundary_three_after_hit is None:
                            print(
                                "g_only_context_wrapper_boundary_three_after_crossing_complete="
                            "no accepted target in three contractions after any first crossing"
                            )
                        if boundary_three_after_hit is not None:
                            outside, wrapper_count = boundary_three_after_hit
                            source_term, first_address = boundary_cases[
                                (outside, wrapper_count)
                            ]
                            witness = None
                            for middle, second_address in g_all_direct_reducts(outside):
                                for third, third_address in g_all_direct_reducts(middle):
                                    for outcome in g_one_step_summary(third)[2]:
                                        wrapped_outcome = outcome
                                        for _ in range(wrapper_count):
                                            wrapped_outcome = g_app(
                                                g_s_summary, wrapped_outcome
                                            )
                                        if not all_g_accepting(wrapped_outcome):
                                            continue
                                        for endpoint, fourth_address in g_all_direct_reducts(third):
                                            state = g_descriptor(endpoint)[0]
                                            for _ in range(wrapper_count):
                                                state = g_app(g_s_summary, state)
                                            if all_g_accepting(state):
                                                witness = (
                                                    second_address, third_address,
                                                    fourth_address, endpoint,
                                                )
                                                break
                                        if witness is not None:
                                            break
                                    if witness is not None:
                                        break
                                if witness is not None:
                                    break
                            if witness is None:
                                raise SystemExit(
                                    "boundary three-after-crossing summary hit did not reconstruct"
                                )
                            second_address, third_address, fourth_address, endpoint = witness
                            base_path = term_paths[source_term]
                            path = tuple(
                                "R" * wrapper_count + address
                                for address in base_path + (
                                    first_address, second_address,
                                    third_address, fourth_address,
                                )
                            )

                            def contract_at(term, address):
                                if address in ("", "root"):
                                    result = g_root_contract(term)
                                    if result is None:
                                        raise SystemExit(
                                            "boundary three-after-crossing witness is not a redex"
                                        )
                                    return result
                                if isinstance(term, str):
                                    raise SystemExit(
                                        "boundary witness address enters a leaf"
                                    )
                                direction, rest = address[0], address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid boundary witness address")

                            replay = matching_context
                            for address in base_path:
                                replay = contract_at(replay, address)
                            if replay != source_term:
                                raise SystemExit("boundary witness source path failed")
                            wrapped = matching_context
                            for _ in range(wrapper_count):
                                wrapped = ("S", wrapped)
                            for address in path:
                                wrapped = contract_at(wrapped, address)
                            expected = endpoint
                            for _ in range(wrapper_count):
                                expected = ("S", expected)
                            if wrapped != expected or not all_g_accepting(
                                g_descriptor(wrapped)[0]
                            ):
                                raise SystemExit("boundary witness replay failed")
                            print(
                                "g_only_context_wrapper_boundary_three_after_crossing_"
                                f"k={wrapper_count}"
                            )
                            print(
                                "g_only_context_wrapper_boundary_three_after_crossing_"
                                f"path={path}"
                            )
                            print(
                                "g_only_context_wrapper_boundary_three_after_crossing_"
                                f"target_leaves={g_term_leaf_count(wrapped)}"
                            )
                            print(
                                "g_only_context_wrapper_boundary_three_after_crossing_"
                                f"target={render(wrapped)}"
                            )
                    if "--g-only-context-wrapper-boundary-four-after-crossing" in sys.argv:
                        @lru_cache(maxsize=2048)
                        def g_four_boundary_one_step_summary(term):
                            """Exact G summaries of all one-step reducts of term."""
                            if term == "S":
                                return (g_descriptor(term)[0], (0,), frozenset())
                            if term == "h":
                                return (g_descriptor(term)[0], (4,), frozenset())
                            left_state, left_head, left_outcomes = \
                                g_four_boundary_one_step_summary(term[0])
                            right_state, _right_head, right_outcomes = \
                                g_four_boundary_one_step_summary(term[1])
                            state = g_app(left_state, right_state)
                            outcomes = {
                                g_app(outcome, right_state)
                                for outcome in left_outcomes
                            }
                            outcomes.update(
                                g_app(left_state, outcome)
                                for outcome in right_outcomes
                            )
                            if left_head[0] == 0:
                                head = (1, right_state)
                            elif left_head[0] == 1:
                                head = (2, left_head[1], right_state)
                            elif left_head[0] == 2:
                                x_state, y_state = left_head[1], left_head[2]
                                root_target = g_app(
                                    g_app(x_state, right_state),
                                    g_app(y_state, right_state),
                                )
                                outcomes.add(root_target)
                                head = (3, root_target)
                            elif left_head[0] == 3:
                                root_target = g_app(left_head[1], right_state)
                                outcomes.add(root_target)
                                head = (3, root_target)
                            else:
                                head = (4,)
                            return (state, head, frozenset(outcomes))

                        if "--g-only-context-summary-transition-collision" in sys.argv:
                            summary_domain_paths = {
                                term: term_paths[term] for term in seen_terms
                            }
                            for source_term in tuple(seen_terms):
                                for reduct, address in g_all_direct_reducts(source_term):
                                    summary_domain_paths.setdefault(
                                        reduct, term_paths[source_term] + (address,)
                                    )
                            summary_domain = set(summary_domain_paths)
                            summary_representatives = {}
                            summary_edges = 0
                            summary_terms_checked = 0
                            summary_collision = None
                            for term in sorted(summary_domain, key=repr):
                                summary_terms_checked += 1
                                one_step_profile = g_four_boundary_one_step_summary(term)
                                successor_profiles = set()
                                for reduct, _address in g_all_direct_reducts(term):
                                    successor_profiles.add(
                                        g_four_boundary_one_step_summary(reduct)
                                    )
                                    summary_edges += 1
                                previous = summary_representatives.get(one_step_profile)
                                if previous is not None and previous[1] != successor_profiles:
                                    summary_collision = (
                                        previous[0], term, previous[1], successor_profiles
                                    )
                                    break
                                summary_representatives.setdefault(
                                    one_step_profile, (term, successor_profiles)
                                )
                            print(
                                "g_only_context_summary_transition_collision_"
                                f"domain_terms={len(summary_domain)} "
                                f"terms_checked={summary_terms_checked} "
                                f"profiles_before_collision={len(summary_representatives)} "
                                f"expanded_edges={summary_edges} "
                                f"found={summary_collision is not None}"
                            )
                            if summary_collision is not None:
                                left_term, right_term, left_next, right_next = summary_collision
                                if left_next - right_next:
                                    present_term, absent_term = left_term, right_term
                                    present_profiles = left_next
                                    absent_profiles = right_next
                                else:
                                    present_term, absent_term = right_term, left_term
                                    present_profiles = right_next
                                    absent_profiles = left_next
                                distinguishing_profile = next(
                                    iter(present_profiles - absent_profiles)
                                )
                                present_witness, present_address = next(
                                    (reduct, address)
                                    for reduct, address in g_all_direct_reducts(present_term)
                                    if g_four_boundary_one_step_summary(reduct) ==
                                    distinguishing_profile
                                )
                                if any(
                                    g_four_boundary_one_step_summary(reduct)
                                    == distinguishing_profile
                                    for reduct, _address in g_all_direct_reducts(absent_term)
                                ):
                                    raise SystemExit(
                                        "summary transition collision failed its exact reduct check"
                                    )

                                def replay_summary_collision_path(term, path):
                                    for address in path:
                                        if address in ("", "root"):
                                            term = g_root_contract(term)
                                            if term is None:
                                                raise SystemExit(
                                                    "summary collision path has a non-redex root"
                                                )
                                            continue
                                        if isinstance(term, str):
                                            raise SystemExit(
                                                "summary collision path enters a leaf"
                                            )
                                        direction, rest = address[0], address[1:]
                                        rest = rest or "root"
                                        if direction == "L":
                                            term = (replay_summary_collision_path(
                                                term[0], (rest,)
                                            ), term[1])
                                        elif direction == "R":
                                            term = (term[0], replay_summary_collision_path(
                                                term[1], (rest,)
                                            ))
                                        else:
                                            raise SystemExit(
                                                "invalid summary collision redex address"
                                            )
                                    return term

                                if replay_summary_collision_path(
                                    matching_context, summary_domain_paths[present_term]
                                ) != present_term or replay_summary_collision_path(
                                    matching_context, summary_domain_paths[absent_term]
                                ) != absent_term or replay_summary_collision_path(
                                    present_term, (present_address,)
                                ) != present_witness:
                                    raise SystemExit(
                                        "summary transition collision witness replay failed"
                                    )
                                print(
                                    "g_only_context_summary_transition_collision_"
                                    f"common_profile={g_four_boundary_one_step_summary(present_term)}"
                                )
                                print(
                                    "g_only_context_summary_transition_collision_"
                                    f"present_leaves={g_term_leaf_count(present_term)} "
                                    f"present={render(present_term)}"
                                )
                                print(
                                    "g_only_context_summary_transition_collision_"
                                    f"absent_leaves={g_term_leaf_count(absent_term)} "
                                    f"absent={render(absent_term)}"
                                )
                                print(
                                    "g_only_context_summary_transition_collision_"
                                    f"present_seed_path={summary_domain_paths[present_term]}"
                                )
                                print(
                                    "g_only_context_summary_transition_collision_"
                                    f"absent_seed_path={summary_domain_paths[absent_term]}"
                                )
                                print(
                                    "g_only_context_summary_transition_collision_"
                                    f"left_only_successor_profile={distinguishing_profile}"
                                )
                                print(
                                    "g_only_context_summary_transition_collision_"
                                    f"present_successor={render(present_witness)}"
                                )
                                print(
                                    "g_only_context_summary_transition_collision_"
                                    f"present_redex_address={present_address} "
                                    f"absent_has_successor=False"
                                )

                                if (
                                    "--g-only-context-summary-transition-wrapper-pump"
                                    in sys.argv
                                ):
                                    s_state = g_descriptor("S")[0]

                                    def wrap_profile(profile):
                                        state, _head, outcomes = profile
                                        return (
                                            g_app(s_state, state),
                                            (1, state),
                                            frozenset(
                                                g_app(s_state, outcome)
                                                for outcome in outcomes
                                            ),
                                        )

                                    def wrap_term(term, count):
                                        for _ in range(count):
                                            term = ("S", term)
                                        return term

                                    def wrapped_profile_orbit(profile, count):
                                        for _ in range(count):
                                            profile = wrap_profile(profile)
                                        return profile

                                    common_profile = g_four_boundary_one_step_summary(
                                        present_term
                                    )
                                    present_successors = {
                                        g_four_boundary_one_step_summary(reduct)
                                        for reduct, _address in
                                        g_all_direct_reducts(present_term)
                                    }
                                    absent_successors = {
                                        g_four_boundary_one_step_summary(reduct)
                                        for reduct, _address in
                                        g_all_direct_reducts(absent_term)
                                    }
                                    if present_successors == absent_successors:
                                        raise SystemExit(
                                            "base transition-profile sets unexpectedly agree"
                                        )

                                    # Each S wrapper is under-applied, so every
                                    # reduct stays inside its body. Verify the
                                    # exact syntax and summary identities at small
                                    # depths before using their structural form.
                                    for depth in range(3):
                                        for base in (present_term, absent_term):
                                            lifted = wrap_term(base, depth)
                                            lifted_reducts = {
                                                reduct for reduct, _address
                                                in g_all_direct_reducts(lifted)
                                            }
                                            expected_reducts = {
                                                wrap_term(reduct, depth)
                                                for reduct, _address
                                                in g_all_direct_reducts(base)
                                            }
                                            if lifted_reducts != expected_reducts:
                                                raise SystemExit(
                                                    "left-S wrapper changed the exact "
                                                    "one-step reduct family"
                                                )
                                            if (
                                                g_four_boundary_one_step_summary(lifted)
                                                != wrapped_profile_orbit(
                                                    g_four_boundary_one_step_summary(base),
                                                    depth,
                                                )
                                            ):
                                                raise SystemExit(
                                                    "left-S profile recurrence failed"
                                                )

                                    orbit_state = (
                                        common_profile,
                                        frozenset(present_successors),
                                        frozenset(absent_successors),
                                    )
                                    orbit_seen = {}
                                    orbit_length = 0
                                    while orbit_state not in orbit_seen:
                                        if orbit_state[1] == orbit_state[2]:
                                            raise SystemExit(
                                                "wrapper pump lost the transition collision"
                                            )
                                        orbit_seen[orbit_state] = orbit_length
                                        orbit_length += 1
                                        orbit_state = (
                                            wrap_profile(orbit_state[0]),
                                            frozenset(
                                                wrap_profile(profile)
                                                for profile in orbit_state[1]
                                            ),
                                            frozenset(
                                                wrap_profile(profile)
                                                for profile in orbit_state[2]
                                            ),
                                        )
                                    preperiod = orbit_seen[orbit_state]
                                    period = orbit_length - preperiod
                                    if orbit_state[1] == orbit_state[2]:
                                        raise SystemExit(
                                            "repeated wrapper-orbit state is not separating"
                                        )
                                    print(
                                        "g_only_context_summary_transition_wrapper_pump_"
                                        f"preperiod={preperiod} period={period} "
                                        f"profile_states={orbit_length} "
                                        "collision_persists=True shallow_checks=3"
                                    )

                                if (
                                    "--g-only-context-two-step-profile-transition-collision"
                                    in sys.argv
                                ):
                                    @lru_cache(maxsize=4096)
                                    def cached_direct_reducts(term):
                                        return tuple(g_all_direct_reducts(term))

                                    @lru_cache(maxsize=4096)
                                    def two_step_profile(term):
                                        return (
                                            g_four_boundary_one_step_summary(term),
                                            frozenset(
                                                g_four_boundary_one_step_summary(reduct)
                                                for reduct, _address
                                                in cached_direct_reducts(term)
                                            ),
                                        )

                                    two_step_representatives = {}
                                    two_step_collision = None
                                    two_step_edges = 0
                                    two_step_terms_checked = 0
                                    for term in sorted(summary_domain, key=repr):
                                        two_step_terms_checked += 1
                                        successor_profiles = frozenset(
                                            two_step_profile(reduct)
                                            for reduct, _address
                                            in cached_direct_reducts(term)
                                        )
                                        two_step_edges += len(cached_direct_reducts(term))
                                        profile = two_step_profile(term)
                                        previous = two_step_representatives.get(profile)
                                        if (
                                            previous is not None
                                            and previous[1] != successor_profiles
                                        ):
                                            two_step_collision = (
                                                previous[0],
                                                term,
                                                previous[1],
                                                successor_profiles,
                                            )
                                            break
                                        two_step_representatives.setdefault(
                                            profile, (term, successor_profiles)
                                        )
                                    print(
                                        "g_only_context_two_step_profile_transition_"
                                        f"domain_terms={len(summary_domain)} "
                                        f"terms_checked={two_step_terms_checked} "
                                        f"profiles={len(two_step_representatives)} "
                                        f"expanded_edges={two_step_edges} "
                                        f"found={two_step_collision is not None}"
                                    )
                                    if two_step_collision is not None:
                                        (
                                            left_term,
                                            right_term,
                                            left_next,
                                            right_next,
                                        ) = two_step_collision
                                        print(
                                            "g_only_context_two_step_profile_transition_"
                                            f"left_leaves={g_term_leaf_count(left_term)} "
                                            f"left_path={summary_domain_paths[left_term]}"
                                        )
                                        print(
                                            "g_only_context_two_step_profile_transition_"
                                            f"right_leaves={g_term_leaf_count(right_term)} "
                                            f"right_path={summary_domain_paths[right_term]}"
                                        )
                                        print(
                                            "g_only_context_two_step_profile_transition_"
                                            f"common_profile={two_step_profile(left_term)}"
                                        )
                                        print(
                                            "g_only_context_two_step_profile_transition_"
                                            f"successor_sets_equal={left_next == right_next}"
                                        )
                                        if (
                                            "--g-only-context-two-step-profile-wrapper-pump"
                                            in sys.argv
                                        ):
                                            s_state = g_descriptor("S")[0]

                                            def lift_p1(profile):
                                                state, _head, outcomes = profile
                                                return (
                                                    g_app(s_state, state),
                                                    (1, state),
                                                    frozenset(
                                                        g_app(s_state, outcome)
                                                        for outcome in outcomes
                                                    ),
                                                )

                                            def lift_p2(profile):
                                                one_step, successor_set = profile
                                                return (
                                                    lift_p1(one_step),
                                                    frozenset(
                                                        lift_p1(successor)
                                                        for successor in successor_set
                                                    ),
                                                )

                                            def lift_p2_orbit(profile, count):
                                                for _ in range(count):
                                                    profile = lift_p2(profile)
                                                return profile

                                            def wrap_term(term, count):
                                                for _ in range(count):
                                                    term = ("S", term)
                                                return term

                                            if left_next == right_next:
                                                raise SystemExit(
                                                    "two-step transition collision disappeared"
                                                )
                                            for depth in range(3):
                                                for base in (left_term, right_term):
                                                    lifted = wrap_term(base, depth)
                                                    if (
                                                        two_step_profile(lifted)
                                                        != lift_p2_orbit(
                                                            two_step_profile(base),
                                                            depth,
                                                        )
                                                    ):
                                                        raise SystemExit(
                                                            "two-step wrapper profile "
                                                            "recurrence failed"
                                                        )
                                                    lifted_reducts = {
                                                        reduct for reduct, _address
                                                        in cached_direct_reducts(lifted)
                                                    }
                                                    expected_reducts = {
                                                        wrap_term(reduct, depth)
                                                        for reduct, _address
                                                        in cached_direct_reducts(base)
                                                    }
                                                    if lifted_reducts != expected_reducts:
                                                        raise SystemExit(
                                                            "two-step wrapper reduct "
                                                            "family changed"
                                                        )

                                            common_q = two_step_profile(left_term)
                                            orbit_state = (
                                                common_q,
                                                frozenset(left_next),
                                                frozenset(right_next),
                                            )
                                            orbit_seen = {}
                                            orbit_length = 0
                                            while orbit_state not in orbit_seen:
                                                if orbit_state[1] == orbit_state[2]:
                                                    raise SystemExit(
                                                        "two-step wrapper pump lost "
                                                        "the transition collision"
                                                    )
                                                orbit_seen[orbit_state] = orbit_length
                                                orbit_length += 1
                                                orbit_state = (
                                                    lift_p2(orbit_state[0]),
                                                    frozenset(
                                                        lift_p2(profile)
                                                        for profile in orbit_state[1]
                                                    ),
                                                    frozenset(
                                                        lift_p2(profile)
                                                        for profile in orbit_state[2]
                                                    ),
                                                )
                                            preperiod = orbit_seen[orbit_state]
                                            period = orbit_length - preperiod
                                            if orbit_state[1] == orbit_state[2]:
                                                raise SystemExit(
                                                    "repeated two-step wrapper state "
                                                    "does not separate"
                                                )
                                            print(
                                                "g_only_context_two_step_profile_"
                                                f"wrapper_pump_preperiod={preperiod} "
                                                f"period={period} "
                                                f"profile_states={orbit_length} "
                                                "collision_persists=True shallow_checks=3"
                                            )

                                    if (
                                        "--g-only-context-three-step-profile-transition-collision"
                                        in sys.argv
                                    ):
                                        @lru_cache(maxsize=512)
                                        def three_step_profile(term):
                                            return (
                                                two_step_profile(term),
                                                frozenset(
                                                    two_step_profile(reduct)
                                                    for reduct, _address
                                                    in cached_direct_reducts(term)
                                                ),
                                            )

                                        three_step_representatives = {}
                                        three_step_collision = None
                                        three_step_terms_checked = 0
                                        three_step_edges = 0
                                        for term in sorted(summary_domain, key=repr):
                                            three_step_terms_checked += 1
                                            profile = three_step_profile(term)
                                            next_profiles = frozenset(
                                                three_step_profile(reduct)
                                                for reduct, _address
                                                in cached_direct_reducts(term)
                                            )
                                            three_step_edges += len(
                                                cached_direct_reducts(term)
                                            )
                                            previous = three_step_representatives.get(
                                                profile
                                            )
                                            if (
                                                previous is not None
                                                and previous[1] != next_profiles
                                            ):
                                                three_step_collision = (
                                                    previous[0],
                                                    term,
                                                    previous[1],
                                                    next_profiles,
                                                )
                                                break
                                            three_step_representatives.setdefault(
                                                profile, (term, next_profiles)
                                            )
                                        print(
                                            "g_only_context_three_step_profile_"
                                            f"domain_terms={len(summary_domain)} "
                                            f"terms_checked={three_step_terms_checked} "
                                            f"profiles={len(three_step_representatives)} "
                                            f"expanded_edges={three_step_edges} "
                                            f"found={three_step_collision is not None}"
                                        )
                                        if three_step_collision is not None:
                                            (
                                                left_term,
                                                right_term,
                                                left_next,
                                                right_next,
                                            ) = three_step_collision
                                            if left_next - right_next:
                                                unique_source = left_term
                                                unique_target = right_term
                                                unique_profiles = left_next - right_next
                                            else:
                                                unique_source = right_term
                                                unique_target = left_term
                                                unique_profiles = right_next - left_next
                                            unique_profile = next(iter(unique_profiles))
                                            unique_reduct, unique_address = next(
                                                (reduct, address)
                                                for reduct, address
                                                in cached_direct_reducts(unique_source)
                                                if three_step_profile(reduct)
                                                == unique_profile
                                            )
                                            if any(
                                                three_step_profile(reduct)
                                                == unique_profile
                                                for reduct, _address
                                                in cached_direct_reducts(unique_target)
                                            ):
                                                raise SystemExit(
                                                    "three-step profile witness "
                                                    "appears on both terms"
                                                )
                                            print(
                                                "g_only_context_three_step_profile_"
                                                f"left_leaves={g_term_leaf_count(left_term)} "
                                                f"left_path={summary_domain_paths[left_term]}"
                                            )
                                            print(
                                                "g_only_context_three_step_profile_"
                                                f"right_leaves={g_term_leaf_count(right_term)} "
                                                f"right_path={summary_domain_paths[right_term]}"
                                            )
                                            print(
                                                "g_only_context_three_step_profile_"
                                                f"profile_equal=True "
                                                f"successor_sets_equal="
                                                f"{left_next == right_next}"
                                            )
                                            print(
                                                "g_only_context_three_step_profile_"
                                                f"unique_source_leaves="
                                                f"{g_term_leaf_count(unique_source)} "
                                                f"unique_source_path="
                                                f"{summary_domain_paths[unique_source]} "
                                                f"redex_address={unique_address} "
                                                f"reduct_leaves="
                                                f"{g_term_leaf_count(unique_reduct)} "
                                                "other_term_has_profile=False"
                                            )
                                            if (
                                                "--g-only-context-fourth-profile-targeted-r120"
                                                in sys.argv
                                            ):
                                                @lru_cache(maxsize=128)
                                                def targeted_four_step_profile(term):
                                                    return (
                                                        three_step_profile(term),
                                                        frozenset(
                                                            three_step_profile(reduct)
                                                            for reduct, _address
                                                            in cached_direct_reducts(term)
                                                        ),
                                                    )

                                                left_four = targeted_four_step_profile(left_term)
                                                right_four = targeted_four_step_profile(right_term)
                                                left_four_next = frozenset(
                                                    targeted_four_step_profile(reduct)
                                                    for reduct, _address
                                                    in cached_direct_reducts(left_term)
                                                )
                                                right_four_next = frozenset(
                                                    targeted_four_step_profile(reduct)
                                                    for reduct, _address
                                                    in cached_direct_reducts(right_term)
                                                )
                                                print(
                                                    "g_only_context_fourth_profile_targeted_r120 "
                                                    f"left_path={summary_domain_paths[left_term]} "
                                                    f"right_path={summary_domain_paths[right_term]} "
                                                    f"radius3_equal=True radius3_successors_equal=False "
                                                    f"radius4_equal={left_four == right_four} "
                                                    f"radius4_successors_equal="
                                                    f"{left_four_next == right_four_next} "
                                                    f"successor_counts="
                                                    f"{len(left_four_next)},{len(right_four_next)} "
                                                    f"profile_cache={targeted_four_step_profile.cache_info()}"
                                                )
                                                if (
                                                    "--g-only-context-fourth-profile-targeted-r120-wrapper-orbit"
                                                    in sys.argv
                                                ):
                                                    s_state = g_descriptor("S")[0]

                                                    def lift_p0(profile):
                                                        state, _head, outcomes = profile
                                                        return (
                                                            g_app(s_state, state),
                                                            (1, state),
                                                            frozenset(
                                                                g_app(s_state, outcome)
                                                                for outcome in outcomes
                                                            ),
                                                        )

                                                    def lift_p1(profile):
                                                        base, successors = profile
                                                        return (
                                                            lift_p0(base),
                                                            frozenset(
                                                                lift_p0(item)
                                                                for item in successors
                                                            ),
                                                        )

                                                    def lift_p2(profile):
                                                        base, successors = profile
                                                        return (
                                                            lift_p1(base),
                                                            frozenset(
                                                                lift_p1(item)
                                                                for item in successors
                                                            ),
                                                        )

                                                    def lift_p3(profile):
                                                        base, successors = profile
                                                        return (
                                                            lift_p2(base),
                                                            frozenset(
                                                                lift_p2(item)
                                                                for item in successors
                                                            ),
                                                        )

                                                    def wrap_left(term, count):
                                                        for _ in range(count):
                                                            term = ("S", term)
                                                        return term

                                                    def lift_p3_n(profile, count):
                                                        for _ in range(count):
                                                            profile = lift_p3(profile)
                                                        return profile

                                                    for depth in range(3):
                                                        for base, expected in (
                                                            (left_term, left_four),
                                                            (right_term, right_four),
                                                        ):
                                                            if targeted_four_step_profile(
                                                                wrap_left(base, depth)
                                                            ) != lift_p3_n(expected, depth):
                                                                raise SystemExit(
                                                                    "targeted radius-four "
                                                                    "wrapper profile mismatch"
                                                                )
                                                            actual = {
                                                                reduct for reduct, _address
                                                                in cached_direct_reducts(
                                                                    wrap_left(base, depth)
                                                                )
                                                            }
                                                            lifted = {
                                                                wrap_left(reduct, depth)
                                                                for reduct, _address
                                                                in cached_direct_reducts(base)
                                                            }
                                                            if actual != lifted:
                                                                raise SystemExit(
                                                                    "targeted wrapper "
                                                                    "reduct family mismatch"
                                                                )

                                                    orbit = (
                                                        left_four, right_four,
                                                        left_four_next, right_four_next,
                                                    )
                                                    seen_orbits = {}
                                                    collision_depths = []
                                                    for depth in range(256):
                                                        if orbit[0] == orbit[1] and orbit[2] != orbit[3]:
                                                            collision_depths.append(depth)
                                                        if orbit in seen_orbits:
                                                            preperiod = seen_orbits[orbit]
                                                            period = depth - preperiod
                                                            cycle_collisions = [
                                                                k for k in collision_depths
                                                                if k >= preperiod
                                                            ]
                                                            print(
                                                                "g_only_context_fourth_profile_"
                                                                "targeted_r120_wrapper_orbit "
                                                                f"preperiod={preperiod} "
                                                                f"period={period} "
                                                                f"states={depth} "
                                                                f"collision_depths={collision_depths} "
                                                                f"cycle_collision={bool(cycle_collisions)} "
                                                                "shallow_checks=3"
                                                            )
                                                            break
                                                        seen_orbits[orbit] = depth
                                                        orbit = (
                                                            lift_p3(orbit[0]),
                                                            lift_p3(orbit[1]),
                                                            frozenset(
                                                                lift_p3(item)
                                                                for item in orbit[2]
                                                            ),
                                                            frozenset(
                                                                lift_p3(item)
                                                                for item in orbit[3]
                                                            ),
                                                        )
                                                    else:
                                                        print(
                                                            "g_only_context_fourth_profile_"
                                                            "targeted_r120_wrapper_orbit "
                                                            "status=stopped_at_256"
                                                        )
                                            if (
                                                "--g-only-context-three-step-profile-wrapper-pump"
                                                in sys.argv
                                            ):
                                                s_state = g_descriptor("S")[0]

                                                def lift_p1(profile):
                                                    state, _head, outcomes = profile
                                                    return (
                                                        g_app(s_state, state),
                                                        (1, state),
                                                        frozenset(
                                                            g_app(s_state, outcome)
                                                            for outcome in outcomes
                                                        ),
                                                    )

                                                def lift_p2(profile):
                                                    one_step, successor_set = profile
                                                    return (
                                                        lift_p1(one_step),
                                                        frozenset(
                                                            lift_p1(successor)
                                                            for successor in successor_set
                                                        ),
                                                    )

                                                def lift_p3(profile):
                                                    two_step, successor_set = profile
                                                    return (
                                                        lift_p2(two_step),
                                                        frozenset(
                                                            lift_p2(successor)
                                                            for successor in successor_set
                                                        ),
                                                    )

                                                def wrap_term(term, count):
                                                    for _ in range(count):
                                                        term = ("S", term)
                                                    return term

                                                def lift_p3_orbit(profile, count):
                                                    for _ in range(count):
                                                        profile = lift_p3(profile)
                                                    return profile

                                                for depth in range(3):
                                                    for base in (left_term, right_term):
                                                        if three_step_profile(
                                                            wrap_term(base, depth)
                                                        ) != lift_p3_orbit(
                                                            three_step_profile(base),
                                                            depth,
                                                        ):
                                                            raise SystemExit(
                                                                "three-step wrapper "
                                                                "profile recurrence failed"
                                                            )
                                                orbit_state = (
                                                    three_step_profile(left_term),
                                                    frozenset(left_next),
                                                    frozenset(right_next),
                                                )
                                                orbit_seen = {}
                                                orbit_length = 0
                                                while orbit_state not in orbit_seen:
                                                    if orbit_state[1] == orbit_state[2]:
                                                        raise SystemExit(
                                                            "three-step wrapper pump "
                                                            "lost the collision"
                                                        )
                                                    orbit_seen[orbit_state] = orbit_length
                                                    orbit_length += 1
                                                    orbit_state = (
                                                        lift_p3(orbit_state[0]),
                                                        frozenset(
                                                            lift_p3(profile)
                                                            for profile in orbit_state[1]
                                                        ),
                                                        frozenset(
                                                            lift_p3(profile)
                                                            for profile in orbit_state[2]
                                                        ),
                                                    )
                                                preperiod = orbit_seen[orbit_state]
                                                period = orbit_length - preperiod
                                                if orbit_state[1] == orbit_state[2]:
                                                    raise SystemExit(
                                                        "three-step repeated state "
                                                        "does not separate"
                                                    )
                                                print(
                                                    "g_only_context_three_step_profile_"
                                                    f"wrapper_pump_preperiod={preperiod} "
                                                    f"period={period} "
                                                    f"profile_states={orbit_length} "
                                                    "collision_persists=True"
                                                )

                                        if (
                                            "--g-only-context-fourth-profile-interned-pair-scan"
                                            in sys.argv
                                        ):
                                            profile0_terms = {}
                                            profile0_intern = {}
                                            profile1_terms = {}
                                            profile1_intern = {}
                                            profile2_terms = {}
                                            profile2_intern = {}
                                            profile3_terms = {}
                                            profile3_intern = {}

                                            def intern_id(intern, key):
                                                if key not in intern:
                                                    intern[key] = len(intern)
                                                return intern[key]

                                            def profile0_id(term):
                                                if term not in profile0_terms:
                                                    profile0_terms[term] = intern_id(
                                                        profile0_intern,
                                                        g_four_boundary_one_step_summary(term),
                                                    )
                                                return profile0_terms[term]

                                            def profile1_id(term):
                                                if term not in profile1_terms:
                                                    profile1_terms[term] = intern_id(
                                                        profile1_intern,
                                                        (
                                                            profile0_id(term),
                                                            frozenset(
                                                                profile0_id(reduct)
                                                                for reduct, _address
                                                                in cached_direct_reducts(term)
                                                            ),
                                                        ),
                                                    )
                                                return profile1_terms[term]

                                            def profile2_id(term):
                                                if term not in profile2_terms:
                                                    profile2_terms[term] = intern_id(
                                                        profile2_intern,
                                                        (
                                                            profile1_id(term),
                                                            frozenset(
                                                                profile1_id(reduct)
                                                                for reduct, _address
                                                                in cached_direct_reducts(term)
                                                            ),
                                                        ),
                                                    )
                                                return profile2_terms[term]

                                            def profile3_id(term):
                                                if term not in profile3_terms:
                                                    profile3_terms[term] = intern_id(
                                                        profile3_intern,
                                                        (
                                                            profile2_id(term),
                                                            frozenset(
                                                                profile2_id(reduct)
                                                                for reduct, _address
                                                                in cached_direct_reducts(term)
                                                            ),
                                                        ),
                                                    )
                                                return profile3_terms[term]

                                            radius3_groups = {}
                                            for term in summary_domain:
                                                radius3_groups.setdefault(
                                                    profile2_id(term), []
                                                ).append(term)
                                            known_left, known_right = three_step_collision[:2]
                                            print(
                                                "g_only_context_fourth_profile_interned_pair_scan_"
                                                f"crosscheck_radius3_objects_equal="
                                                f"{three_step_profile(known_left) == three_step_profile(known_right)} "
                                                f"radius3_ids_equal="
                                                f"{profile2_id(known_left) == profile2_id(known_right)} "
                                                f"radius4_ids_equal="
                                                f"{profile3_id(known_left) == profile3_id(known_right)}"
                                            )
                                            duplicate_groups = [
                                                group for group in radius3_groups.values()
                                                if len(group) > 1
                                            ]
                                            candidate_terms = sum(
                                                len(group) for group in duplicate_groups
                                            )
                                            interned_collision = None
                                            interned_candidates_checked = 0
                                            interned_edges = 0
                                            for group in duplicate_groups:
                                                representatives = {}
                                                for term in group:
                                                    interned_candidates_checked += 1
                                                    profile = profile3_id(term)
                                                    next_profiles = frozenset(
                                                        profile3_id(reduct)
                                                        for reduct, _address
                                                        in cached_direct_reducts(term)
                                                    )
                                                    interned_edges += len(
                                                        cached_direct_reducts(term)
                                                    )
                                                    previous = representatives.get(profile)
                                                    if (
                                                        previous is not None
                                                        and previous[1] != next_profiles
                                                    ):
                                                        interned_collision = (
                                                            previous[0], term,
                                                            previous[1], next_profiles,
                                                        )
                                                        break
                                                    representatives.setdefault(
                                                        profile, (term, next_profiles)
                                                    )
                                                if interned_collision is not None:
                                                    break
                                            print(
                                                "g_only_context_fourth_profile_interned_pair_scan "
                                                f"domain_terms={len(summary_domain)} "
                                                f"radius3_groups={len(radius3_groups)} "
                                                f"duplicate_groups={len(duplicate_groups)} "
                                                f"candidate_terms={candidate_terms} "
                                                f"candidates_checked={interned_candidates_checked} "
                                                f"expanded_edges={interned_edges} "
                                                f"found={interned_collision is not None} "
                                                f"intern_sizes={len(profile0_intern)},"
                                                f"{len(profile1_intern)},{len(profile2_intern)},"
                                                f"{len(profile3_intern)}"
                                            )
                                            if interned_collision is not None:
                                                (
                                                    left_term, right_term,
                                                    left_next, right_next,
                                                ) = interned_collision
                                                print(
                                                    "g_only_context_fourth_profile_interned_pair_"
                                                    f"left_leaves={g_term_leaf_count(left_term)} "
                                                    f"left_path={summary_domain_paths[left_term]}"
                                                )
                                                print(
                                                    "g_only_context_fourth_profile_interned_pair_"
                                                    f"right_leaves={g_term_leaf_count(right_term)} "
                                                    f"right_path={summary_domain_paths[right_term]}"
                                                )

                                        if (
                                            "--g-only-context-four-step-profile-transition-collision"
                                            in sys.argv
                                        ):
                                            @lru_cache(maxsize=256)
                                            def four_step_profile(term):
                                                return (
                                                    three_step_profile(term),
                                                    frozenset(
                                                        three_step_profile(reduct)
                                                        for reduct, _address
                                                        in cached_direct_reducts(term)
                                                    ),
                                                )

                                            four_representatives = {}
                                            four_collision = None
                                            four_terms_checked = 0
                                            four_edges = 0
                                            for term in sorted(summary_domain, key=repr):
                                                four_terms_checked += 1
                                                profile = four_step_profile(term)
                                                next_profiles = frozenset(
                                                    four_step_profile(reduct)
                                                    for reduct, _address
                                                    in cached_direct_reducts(term)
                                                )
                                                four_edges += len(
                                                    cached_direct_reducts(term)
                                                )
                                                previous = four_representatives.get(profile)
                                                if (
                                                    previous is not None
                                                    and previous[1] != next_profiles
                                                ):
                                                    four_collision = (
                                                        previous[0],
                                                        term,
                                                        previous[1],
                                                        next_profiles,
                                                    )
                                                    break
                                                four_representatives.setdefault(
                                                    profile, (term, next_profiles)
                                                )
                                            print(
                                                "g_only_context_four_step_profile_"
                                                f"domain_terms={len(summary_domain)} "
                                                f"terms_checked={four_terms_checked} "
                                                f"profiles={len(four_representatives)} "
                                                f"expanded_edges={four_edges} "
                                                f"found={four_collision is not None}"
                                            )
                                            if four_collision is not None:
                                                (
                                                    left_term,
                                                    right_term,
                                                    left_next,
                                                    right_next,
                                                ) = four_collision
                                                print(
                                                    "g_only_context_four_step_profile_"
                                                    f"left_leaves={g_term_leaf_count(left_term)} "
                                                    f"left_path={summary_domain_paths[left_term]}"
                                                )
                                                print(
                                                    "g_only_context_four_step_profile_"
                                                    f"right_leaves={g_term_leaf_count(right_term)} "
                                                    f"right_path={summary_domain_paths[right_term]}"
                                                )
                                                print(
                                                    "g_only_context_four_step_profile_"
                                                    f"profile_equal=True "
                                                    f"successor_sets_equal="
                                                    f"{left_next == right_next}"
                                                )
                                                if (
                                                    "--g-only-context-four-step-profile-wrapper-pump"
                                                    in sys.argv
                                                ):
                                                    def lift_p4(profile):
                                                        three_profile, successors = profile
                                                        return (
                                                            lift_p3(three_profile),
                                                            frozenset(
                                                                lift_p3(successor)
                                                                for successor in successors
                                                            ),
                                                        )

                                                    def lift_p4_orbit(profile, count):
                                                        for _ in range(count):
                                                            profile = lift_p4(profile)
                                                        return profile

                                                    def wrap_term(term, count):
                                                        for _ in range(count):
                                                            term = ("S", term)
                                                        return term

                                                    for depth in range(3):
                                                        for base in (left_term, right_term):
                                                            if four_step_profile(
                                                                wrap_term(base, depth)
                                                            ) != lift_p4_orbit(
                                                                four_step_profile(base),
                                                                depth,
                                                            ):
                                                                raise SystemExit(
                                                                    "four-step wrapper "
                                                                    "profile recurrence failed"
                                                                )
                                                    if left_next - right_next:
                                                        left_unique = left_next - right_next
                                                    else:
                                                        left_unique = right_next - left_next
                                                    if not left_unique:
                                                        raise SystemExit(
                                                            "four-step collision has no "
                                                            "distinguishing successor"
                                                        )
                                                    orbit_state = (
                                                        four_step_profile(left_term),
                                                        frozenset(left_next),
                                                        frozenset(right_next),
                                                    )
                                                    orbit_seen = {}
                                                    orbit_length = 0
                                                    while orbit_state not in orbit_seen:
                                                        if orbit_state[1] == orbit_state[2]:
                                                            raise SystemExit(
                                                                "four-step wrapper pump "
                                                                "lost the collision"
                                                            )
                                                        orbit_seen[orbit_state] = orbit_length
                                                        orbit_length += 1
                                                        orbit_state = (
                                                            lift_p4(orbit_state[0]),
                                                            frozenset(
                                                                lift_p4(profile)
                                                                for profile in orbit_state[1]
                                                            ),
                                                            frozenset(
                                                                lift_p4(profile)
                                                                for profile in orbit_state[2]
                                                            ),
                                                        )
                                                    preperiod = orbit_seen[orbit_state]
                                                    period = orbit_length - preperiod
                                                    if orbit_state[1] == orbit_state[2]:
                                                        raise SystemExit(
                                                            "four-step repeated state "
                                                            "does not separate"
                                                        )
                                                    print(
                                                        "g_only_context_four_step_profile_"
                                                        f"wrapper_pump_preperiod={preperiod} "
                                                        f"period={period} "
                                                        f"profile_states={orbit_length} "
                                                        "collision_persists=True"
                                                    )

                                        if (
                                            "--g-only-context-four-step-profile-stream"
                                            in sys.argv
                                        ):
                                            @lru_cache(maxsize=256)
                                            def stream_direct_reducts(term):
                                                return tuple(g_all_direct_reducts(term))

                                            @lru_cache(maxsize=512)
                                            def stream_profile(term, radius):
                                                if radius == 0:
                                                    return g_four_boundary_one_step_summary(term)
                                                return (
                                                    stream_profile(term, radius - 1),
                                                    frozenset(
                                                        stream_profile(reduct, radius - 1)
                                                        for reduct, _address
                                                        in stream_direct_reducts(term)
                                                    ),
                                                )

                                            radius_three_groups = {}
                                            stream_terms_checked = 0
                                            for term in sorted(summary_domain, key=repr):
                                                stream_terms_checked += 1
                                                radius_three_groups.setdefault(
                                                    stream_profile(term, 3), []
                                                ).append(term)

                                            radius_four_groups = {}
                                            duplicate_radius_three_groups = 0
                                            for terms in radius_three_groups.values():
                                                if len(terms) < 2:
                                                    continue
                                                duplicate_radius_three_groups += 1
                                                for term in terms:
                                                    radius_four_groups.setdefault(
                                                        stream_profile(term, 4), []
                                                    ).append(term)

                                            stream_collision = None
                                            stream_edges = 0
                                            for terms in radius_four_groups.values():
                                                if len(terms) < 2:
                                                    continue
                                                representatives = {}
                                                for term in terms:
                                                    successor_profiles = frozenset(
                                                        stream_profile(reduct, 4)
                                                        for reduct, _address
                                                        in stream_direct_reducts(term)
                                                    )
                                                    stream_edges += len(
                                                        stream_direct_reducts(term)
                                                    )
                                                    previous = representatives.get(
                                                        stream_profile(term, 4)
                                                    )
                                                    if (
                                                        previous is not None
                                                        and previous[1] != successor_profiles
                                                    ):
                                                        stream_collision = (
                                                            previous[0],
                                                            term,
                                                            previous[1],
                                                            successor_profiles,
                                                        )
                                                        break
                                                    representatives.setdefault(
                                                        stream_profile(term, 4),
                                                        (term, successor_profiles),
                                                    )
                                                if stream_collision is not None:
                                                    break

                                            print(
                                                "g_only_context_four_step_profile_stream_"
                                                f"domain_terms={len(summary_domain)} "
                                                f"terms_checked={stream_terms_checked} "
                                                f"radius_three_profiles="
                                                f"{len(radius_three_groups)} "
                                                f"duplicate_radius_three_groups="
                                                f"{duplicate_radius_three_groups} "
                                                f"radius_four_profiles="
                                                f"{len(radius_four_groups)} "
                                                f"successor_edges={stream_edges} "
                                                f"found={stream_collision is not None}"
                                            )
                                            if stream_collision is not None:
                                                (
                                                    left_term,
                                                    right_term,
                                                    left_next,
                                                    right_next,
                                                ) = stream_collision
                                                print(
                                                    "g_only_context_four_step_profile_stream_"
                                                    f"left_leaves={g_term_leaf_count(left_term)} "
                                                    f"left_path={summary_domain_paths[left_term]}"
                                                )
                                                print(
                                                    "g_only_context_four_step_profile_stream_"
                                                    f"right_leaves={g_term_leaf_count(right_term)} "
                                                    f"right_path={summary_domain_paths[right_term]}"
                                                )
                                                print(
                                                    "g_only_context_four_step_profile_stream_"
                                                    f"profile_equal=True "
                                                    f"successor_sets_equal="
                                                    f"{left_next == right_next}"
                                                )
                                                if (
                                                    "--g-only-context-four-step-profile-stream-wrapper-pump"
                                                    in sys.argv
                                                ):
                                                    s_state = g_descriptor("S")[0]

                                                    def stream_lift_profile(profile, radius):
                                                        if radius == 0:
                                                            state, _head, outcomes = profile
                                                            return (
                                                                g_app(s_state, state),
                                                                (1, state),
                                                                frozenset(
                                                                    g_app(s_state, outcome)
                                                                    for outcome in outcomes
                                                                ),
                                                            )
                                                        base, successors = profile
                                                        return (
                                                            stream_lift_profile(base, radius - 1),
                                                            frozenset(
                                                                stream_lift_profile(item, radius - 1)
                                                                for item in successors
                                                            ),
                                                        )

                                                    def stream_wrap_term(term, count):
                                                        for _ in range(count):
                                                            term = ("S", term)
                                                        return term

                                                    if left_next - right_next:
                                                        unique_profiles = left_next - right_next
                                                        unique_source, other_term = (
                                                            left_term, right_term
                                                        )
                                                    else:
                                                        unique_profiles = right_next - left_next
                                                        unique_source, other_term = (
                                                            right_term, left_term
                                                        )
                                                    unique_profile = next(
                                                        iter(unique_profiles)
                                                    )
                                                    unique_reduct, unique_address = next(
                                                        (reduct, address)
                                                        for reduct, address
                                                        in stream_direct_reducts(unique_source)
                                                        if stream_profile(reduct, 4)
                                                        == unique_profile
                                                    )
                                                    if any(
                                                        stream_profile(reduct, 4)
                                                        == unique_profile
                                                        for reduct, _address
                                                        in stream_direct_reducts(other_term)
                                                    ):
                                                        raise SystemExit(
                                                            "streamed fourth-radius witness "
                                                            "appears on both terms"
                                                        )
                                                    for depth in range(3):
                                                        for base in (left_term, right_term):
                                                            lifted = stream_wrap_term(base, depth)
                                                            if stream_profile(lifted, 4) != \
                                                                    stream_lift_profile(
                                                                        stream_profile(base, 4),
                                                                        4,
                                                                    ):
                                                                raise SystemExit(
                                                                    "streamed fourth-radius "
                                                                    "wrapper map failed"
                                                                )
                                                            lifted_reducts = {
                                                                reduct for reduct, _address
                                                                in stream_direct_reducts(lifted)
                                                            }
                                                            expected_reducts = {
                                                                stream_wrap_term(reduct, depth)
                                                                for reduct, _address
                                                                in stream_direct_reducts(base)
                                                            }
                                                            if lifted_reducts != expected_reducts:
                                                                raise SystemExit(
                                                                    "streamed wrapper redex "
                                                                    "family changed"
                                                                )

                                                    orbit_state = (
                                                        stream_profile(left_term, 4),
                                                        frozenset(left_next),
                                                        frozenset(right_next),
                                                    )
                                                    orbit_seen = {}
                                                    orbit_length = 0
                                                    while orbit_state not in orbit_seen:
                                                        if orbit_state[1] == orbit_state[2]:
                                                            raise SystemExit(
                                                                "streamed fourth-radius pump "
                                                                "lost its collision"
                                                            )
                                                        orbit_seen[orbit_state] = orbit_length
                                                        orbit_length += 1
                                                        orbit_state = (
                                                            stream_lift_profile(orbit_state[0], 4),
                                                            frozenset(
                                                                stream_lift_profile(item, 4)
                                                                for item in orbit_state[1]
                                                            ),
                                                            frozenset(
                                                                stream_lift_profile(item, 4)
                                                                for item in orbit_state[2]
                                                            ),
                                                        )
                                                    preperiod = orbit_seen[orbit_state]
                                                    period = orbit_length - preperiod
                                                    if orbit_state[1] == orbit_state[2]:
                                                        raise SystemExit(
                                                            "streamed fourth-radius cycle "
                                                            "does not separate"
                                                        )
                                                    print(
                                                        "g_only_context_four_step_profile_stream_"
                                                        f"unique_source_path="
                                                        f"{summary_domain_paths[unique_source]} "
                                                        f"redex_address={unique_address} "
                                                        f"reduct_leaves="
                                                        f"{g_term_leaf_count(unique_reduct)} "
                                                        "other_term_has_profile=False"
                                                    )
                                                    print(
                                                        "g_only_context_four_step_profile_stream_"
                                                        f"wrapper_pump_preperiod={preperiod} "
                                                        f"period={period} "
                                                        f"profile_states={orbit_length} "
                                                        "collision_persists=True"
                                                    )

                        g_s_summary = g_descriptor("S")[0]
                        max_wrapper = max(
                            leaf_cap - g_term_leaf_count(term)
                            for term in seen_terms
                        )
                        wrapper_acceptance_masks = {}

                        def accepting_wrapper_mask(summary):
                            if summary not in wrapper_acceptance_masks:
                                current = summary
                                accepted_counts = 0
                                for wrapper_count in range(max_wrapper + 1):
                                    if all_g_accepting(current):
                                        accepted_counts |= 1 << wrapper_count
                                    current = g_app(g_s_summary, current)
                                wrapper_acceptance_masks[summary] = accepted_counts
                            return wrapper_acceptance_masks[summary]

                        boundary_cases = {}
                        boundary_wrapper_masks = {}
                        for source_term in seen_terms:
                            source_max_wrapper = leaf_cap - g_term_leaf_count(source_term)
                            reducts = {}
                            for outside, address in g_all_direct_reducts(source_term):
                                reducts.setdefault(outside, address)
                            for outside, address in reducts.items():
                                first_crossing_wrapper = max(
                                    0, leaf_cap + 1 - g_term_leaf_count(outside)
                                )
                                for wrapper_count in range(
                                    first_crossing_wrapper, source_max_wrapper + 1
                                ):
                                    boundary_cases.setdefault(
                                        (outside, wrapper_count),
                                        (source_term, address),
                                    )
                                    boundary_wrapper_masks[outside] = (
                                        boundary_wrapper_masks.get(outside, 0)
                                        | (1 << wrapper_count)
                                    )
                        all_boundary_terms = sorted(boundary_wrapper_masks, key=repr)
                        range_prefix = (
                            "--g-only-context-wrapper-boundary-four-after-crossing-range="
                        )
                        range_arg = next(
                            (arg for arg in sys.argv if arg.startswith(range_prefix)),
                            None,
                        )
                        if range_arg is None:
                            range_start, range_stop = 0, len(all_boundary_terms)
                        else:
                            try:
                                range_start, range_stop = map(
                                    int, range_arg[len(range_prefix):].split(":", 1)
                                )
                            except (TypeError, ValueError):
                                raise SystemExit(
                                    "boundary range must have form START:STOP"
                                )
                            if not (
                                0 <= range_start <= range_stop <= len(all_boundary_terms)
                            ):
                                raise SystemExit("boundary range is outside the exact domain")
                        boundary_terms = all_boundary_terms[range_start:range_stop]
                        full_boundary_range = (
                            range_start == 0 and range_stop == len(all_boundary_terms)
                        )
                        four_after_middle_terms = 0
                        four_after_third_terms = 0
                        four_after_fourth_terms = 0
                        four_after_outcome_summaries = 0
                        boundary_four_hit = None
                        boundary_four_witness = None
                        for outside_index, outside in enumerate(boundary_terms):
                            if outside_index % 100 == 0:
                                print(
                                    "g_only_context_wrapper_boundary_four_after_crossing_"
                                    f"progress={outside_index}/{len(boundary_terms)}"
                                )
                            accepted_here = False
                            for middle, second_address in g_all_direct_reducts(outside):
                                four_after_middle_terms += 1
                                for third, third_address in g_all_direct_reducts(middle):
                                    four_after_third_terms += 1
                                    for fourth, fourth_address in g_all_direct_reducts(third):
                                        four_after_fourth_terms += 1
                                        outcomes = g_four_boundary_one_step_summary(fourth)[2]
                                        four_after_outcome_summaries += len(outcomes)
                                        for outcome in outcomes:
                                            candidate_wrappers = (
                                                accepting_wrapper_mask(outcome)
                                                & boundary_wrapper_masks[outside]
                                            )
                                            while candidate_wrappers:
                                                wrapper_count = (
                                                    candidate_wrappers & -candidate_wrappers
                                                ).bit_length() - 1
                                                candidate_wrappers &= candidate_wrappers - 1
                                                for endpoint, fifth_address in \
                                                    g_all_direct_reducts(fourth):
                                                    state = g_descriptor(endpoint)[0]
                                                    for _ in range(wrapper_count):
                                                        state = g_app(g_s_summary, state)
                                                    if all_g_accepting(state):
                                                        boundary_four_hit = (
                                                            outside, wrapper_count
                                                        )
                                                        boundary_four_witness = (
                                                            second_address, third_address,
                                                            fourth_address, fifth_address,
                                                            endpoint,
                                                        )
                                                        accepted_here = True
                                                        break
                                                if accepted_here:
                                                    break
                                            if accepted_here:
                                                break
                                        if accepted_here:
                                            break
                                    if accepted_here:
                                        break
                                if accepted_here:
                                    break
                            if accepted_here:
                                break

                        print(
                            "g_only_context_wrapper_boundary_four_after_crossing_"
                            f"domain_boundary_terms={len(all_boundary_terms)} "
                            f"range={range_start}:{range_stop} "
                            f"range_terms={len(boundary_terms)} "
                            f"middle_occurrences={four_after_middle_terms} "
                            f"third_occurrences={four_after_third_terms} "
                            f"fourth_occurrences={four_after_fourth_terms} "
                            f"outcome_summaries={four_after_outcome_summaries} "
                            f"hit={boundary_four_hit is not None} "
                            f"memo={g_four_boundary_one_step_summary.cache_info()}"
                        )
                        if not boundary_terms and \
                           "--g-only-context-summary-transition-collision" in sys.argv:
                            print(
                                "g_only_context_wrapper_boundary_four_after_crossing_"
                                "boundary_scan=skipped_for_collision_mode"
                            )
                        elif complete_size_slice and full_boundary_range and \
                           boundary_four_hit is None:
                            print(
                                "g_only_context_wrapper_boundary_four_after_crossing_complete="
                                "no accepted target in four contractions after any first crossing"
                            )
                        elif complete_size_slice and boundary_four_hit is None:
                            print(
                                "g_only_context_wrapper_boundary_four_after_crossing_chunk_complete="
                                "no accepted target among selected boundary terms"
                            )
                        if boundary_four_hit is not None:
                            outside, wrapper_count = boundary_four_hit
                            source_term, first_address = boundary_cases[
                                (outside, wrapper_count)
                            ]
                            if boundary_four_witness is None:
                                raise SystemExit(
                                    "boundary four-after-crossing summary hit did not reconstruct"
                                )
                            second_address, third_address, fourth_address, fifth_address, endpoint = \
                                boundary_four_witness
                            base_path = term_paths[source_term]
                            path = tuple(
                                "R" * wrapper_count + address
                                for address in base_path + (
                                    first_address, second_address, third_address,
                                    fourth_address, fifth_address,
                                )
                            )

                            def contract_at(term, address):
                                if address in ("", "root"):
                                    result = g_root_contract(term)
                                    if result is None:
                                        raise SystemExit(
                                            "boundary four-after-crossing witness is not a redex"
                                        )
                                    return result
                                if isinstance(term, str):
                                    raise SystemExit(
                                        "four-step boundary witness address enters a leaf"
                                    )
                                direction, rest = address[0], address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid four-step boundary address")

                            replay = matching_context
                            for address in base_path:
                                replay = contract_at(replay, address)
                            if replay != source_term:
                                raise SystemExit("four-step boundary source path failed")
                            wrapped = matching_context
                            for _ in range(wrapper_count):
                                wrapped = ("S", wrapped)
                            for address in path:
                                wrapped = contract_at(wrapped, address)
                            expected = endpoint
                            for _ in range(wrapper_count):
                                expected = ("S", expected)
                            if wrapped != expected or not all_g_accepting(
                                g_descriptor(wrapped)[0]
                            ):
                                raise SystemExit("four-step boundary witness replay failed")
                            print(
                                "g_only_context_wrapper_boundary_four_after_crossing_"
                                f"k={wrapper_count}"
                            )
                            print(
                                "g_only_context_wrapper_boundary_four_after_crossing_"
                                f"path={path}"
                            )
                            print(
                                "g_only_context_wrapper_boundary_four_after_crossing_"
                                f"target_leaves={g_term_leaf_count(wrapped)}"
                            )
                            print(
                                "g_only_context_wrapper_boundary_four_after_crossing_"
                                f"target={render(wrapped)}"
                            )
                    if "--g-only-context-wrapper-slice" in sys.argv:
                        wrapper_checks = 0
                        wrapper_hits = []
                        g_s_summary = g_descriptor("S")[0]
                        for reachable in seen_terms:
                            base_leaves = g_term_leaf_count(reachable)
                            summary = g_descriptor(reachable)[0]
                            for wrapper_count in range(leaf_cap - base_leaves + 1):
                                wrapper_checks += 1
                                if all_g_accepting(summary):
                                    wrapper_hits.append((reachable, wrapper_count))
                                summary = g_app(g_s_summary, summary)
                        print(f"g_only_context_wrapper_slice_checks={wrapper_checks}")
                        print(f"g_only_context_wrapper_slice_accepting={len(wrapper_hits)}")
                        if complete_size_slice and not wrapper_hits:
                            print(
                                "g_only_context_wrapper_slice_complete_no_accept="
                                f"all wrapper counts k>=0 with endpoint leaves<=128"
                            )
                        if wrapper_hits:
                            reachable, wrapper_count = wrapper_hits[0]
                            base_path = term_paths[reachable]

                            def contract_at(term, address):
                                if address in ("", "root"):
                                    reduct = g_root_contract(term)
                                    if reduct is None:
                                        raise SystemExit("recorded root address is not a redex")
                                    return reduct
                                if isinstance(term, str):
                                    raise SystemExit("recorded redex address enters a leaf")
                                direction, rest = address[0], address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid redex address")

                            def wrap_left(term, count):
                                for _ in range(count):
                                    term = ("S", term)
                                return term

                            base_check = matching_context
                            for address in base_path:
                                base_check = contract_at(base_check, address)
                            if base_check != reachable:
                                raise SystemExit("stored base path does not replay")
                            wrapped_check = wrap_left(matching_context, wrapper_count)
                            for address in base_path:
                                wrapped_check = contract_at(
                                    wrapped_check, "R" * wrapper_count + address
                                )
                            endpoint = wrap_left(reachable, wrapper_count)
                            if wrapped_check != endpoint or \
                               not all_g_accepting(g_descriptor(endpoint)[0]):
                                raise SystemExit("wrapped accepting path replay failed")
                            print(f"g_only_context_wrapper_hit_k={wrapper_count}")
                            print(f"g_only_context_wrapper_hit_path={base_path}")
                            print(f"g_only_context_wrapper_hit_source={render(wrap_left(matching_context, wrapper_count))}")
                            print(f"g_only_context_wrapper_hit_target={render(endpoint)}")
                    if "--g-only-context-wrapper-frontier" in sys.argv:
                        wrapper_sources = 0
                        wrapper_reduct_checks = 0
                        wrapper_frontier_hit = None
                        g_s_summary = g_descriptor("S")[0]
                        for reachable in seen_terms:
                            base_leaves = g_term_leaf_count(reachable)
                            reduct_summaries = [
                                (g_descriptor(reduct)[0], address)
                                for reduct, address in g_all_direct_reducts(reachable)
                            ]
                            summary = g_descriptor(reachable)[0]
                            for wrapper_count in range(leaf_cap - base_leaves + 1):
                                wrapper_sources += 1
                                if all_g_accepting(summary):
                                    wrapper_frontier_hit = (
                                        reachable, wrapper_count, None
                                    )
                                    break
                                for reduct_summary, address in reduct_summaries:
                                    wrapper_reduct_checks += 1
                                    wrapped_summary = reduct_summary
                                    for _ in range(wrapper_count):
                                        wrapped_summary = g_app(g_s_summary, wrapped_summary)
                                    if all_g_accepting(wrapped_summary):
                                        wrapper_frontier_hit = (
                                            reachable, wrapper_count, address
                                        )
                                        break
                                if wrapper_frontier_hit is not None:
                                    break
                                summary = g_app(g_s_summary, summary)
                            if wrapper_frontier_hit is not None:
                                break
                        print(
                            f"g_only_context_wrapper_frontier_sources={wrapper_sources} "
                            f"reduct_checks={wrapper_reduct_checks} "
                            f"hit={wrapper_frontier_hit is not None}"
                        )
                        if complete_size_slice and wrapper_frontier_hit is None:
                            print(
                                "g_only_context_wrapper_frontier_complete="
                                "no accepted endpoint or direct reduct from any wrapped in-slice term"
                            )
                        if wrapper_frontier_hit is not None:
                            reachable, wrapper_count, address = wrapper_frontier_hit
                            base_path = term_paths[reachable]

                            def contract_at(term, redex_address):
                                if redex_address in ("", "root"):
                                    result = g_root_contract(term)
                                    if result is None:
                                        raise SystemExit("wrapper frontier address is not a root redex")
                                    return result
                                if isinstance(term, str):
                                    raise SystemExit("wrapper frontier address enters a leaf")
                                direction, rest = redex_address[0], redex_address[1:]
                                rest = rest or "root"
                                if direction == "L":
                                    return (contract_at(term[0], rest), term[1])
                                if direction == "R":
                                    return (term[0], contract_at(term[1], rest))
                                raise SystemExit("invalid wrapper frontier address")

                            def wrap_left(term, count):
                                for _ in range(count):
                                    term = ("S", term)
                                return term

                            source = wrap_left(matching_context, wrapper_count)
                            replay = matching_context
                            for base_address in base_path:
                                replay = contract_at(replay, base_address)
                            if replay != reachable:
                                raise SystemExit("wrapper frontier base path replay failed")
                            if address is not None:
                                source_replay = source
                                for base_address in base_path:
                                    source_replay = contract_at(
                                        source_replay,
                                        "R" * wrapper_count + base_address,
                                    )
                                endpoint = contract_at(
                                    source_replay,
                                    "R" * wrapper_count + address,
                                )
                                if not all_g_accepting(g_descriptor(endpoint)[0]):
                                    raise SystemExit("wrapper frontier target failed summary")
                            else:
                                endpoint = source
                                for base_address in base_path:
                                    endpoint = contract_at(
                                        endpoint,
                                        "R" * wrapper_count + base_address,
                                    )
                                if not all_g_accepting(g_descriptor(endpoint)[0]):
                                    raise SystemExit("wrapped endpoint failed summary")
                            print(f"g_only_context_wrapper_frontier_k={wrapper_count}")
                            print(f"g_only_context_wrapper_frontier_base_path={base_path}")
                            print(f"g_only_context_wrapper_frontier_redex={address}")
                            print(f"g_only_context_wrapper_frontier_source={render(source)}")
                            print(f"g_only_context_wrapper_frontier_target={render(endpoint)}")

                reduct, address = g_strict_lo_step(src_term)
                target_mask = pair[1][0][1]
                if target_mask == 0 or (target_mask & ~g_accept_mask) != 0:
                    raise SystemExit("G-only target marks are not all accepting")
                print(f"g_only_first_match={pair}")
                print(f"g_only_matching_seed_context={render(matching_context)}")
                print(f"g_only_LO_address={address}")
                print(f"g_only_LO_target_matches={reduct == dst_term}")
                print(
                    "g_only_leaf_counts_source_context_target="
                    f"{(g_term_leaf_count(src_term), g_term_leaf_count(matching_context), g_term_leaf_count(dst_term))}"
                )
                print(f"g_only_retained_source={render(src_term)}")
                print(f"g_only_retained_target={render(dst_term)}")

                pump_source, pump_context, pump_target = (
                    src_term, matching_context, dst_term
                )
                seen_targets = {}
                target_orbit = []
                context_orbit = []
                pump_complete = False
                for k in range(260):
                    if g_descriptor(pump_source) != g_descriptor(pump_context):
                        raise SystemExit(f"G-only pumped collision failed at {k}")
                    context_signature = g_descriptor(pump_context)
                    context_orbit.append((
                        k, context_signature,
                        all_g_accepting(context_signature[0]),
                    ))
                    target_signature = g_descriptor(pump_target)
                    target_accepted = all_g_accepting(target_signature[0])
                    if target_signature in seen_targets:
                        cycle_start = seen_targets[target_signature]
                        pump_complete = True
                        break
                    seen_targets[target_signature] = k
                    target_orbit.append((k, target_signature, target_accepted))
                    if k < 3:
                        lifted_reduct, lifted_address = g_strict_lo_step(pump_source)
                        if lifted_reduct != pump_target or \
                           lifted_address != ("R" * k + address):
                            raise SystemExit(f"G-only strict-LO pump failed at {k}")
                    pump_source = ("S", pump_source)
                    pump_context = ("S", pump_context)
                    pump_target = ("S", pump_target)
                else:
                    cycle_start = 0
                cycle = target_orbit[cycle_start:]
                all_accepted = bool(target_orbit) and all(
                    row[2] for row in target_orbit
                )
                print(f"g_only_pump_target_orbit_prefix={target_orbit[:8]}")
                print(f"g_only_pump_context_orbit_prefix={context_orbit[:8]}")
                print(
                    f"g_only_pump_cycle_start={cycle_start} "
                    f"period={len(cycle)} complete={pump_complete}"
                )
                print(f"g_only_pump_all_targets_G_accepting={all_accepted}")

    if "--audit-positive-b06-six-step-descriptors" in sys.argv:
        # One concrete source-level instance for the constructive lane's
        # descriptor question. This only instantiates the cited Tpl grammar;
        # it does not search B06 configurations or prove the general theorem.
        B_term = ("S", "S")

        def b06_tower(n):
            if n == 0:
                return (("S", B_term), B_term)
            return (B_term, b06_tower(n - 1))

        def b06_frame(n):
            return (("S", b06_tower(n)), b06_tower(n + 1))

        def b06_active(payload):
            return ((b06_tower(2), payload), (b06_tower(3), payload))

        def b06_payload(counter, frame_level, seed):
            return ((b06_tower(counter), ("S", b06_frame(frame_level))), seed)

        def b06_spine(term):
            args = []
            while not isinstance(term, str):
                args.append(term[1])
                term = term[0]
            args.reverse()
            return term, args

        def b06_root_contract(term):
            head, args = b06_spine(term)
            if head != "S" or len(args) < 3:
                return None
            result = ((args[0], args[2]), (args[1], args[2]))
            for extra in args[3:]:
                result = (result, extra)
            return result

        def b06_lo_step(term):
            contracted = b06_root_contract(term)
            if contracted is not None:
                return contracted, "root"
            if isinstance(term, str):
                return None, None
            next_left, address = b06_lo_step(term[0])
            if address is not None:
                return (next_left, term[1]), "L" + address
            next_right, address = b06_lo_step(term[1])
            if address is not None:
                return (term[0], next_right), "R" + address
            return None, None

        def b06_leaf_count(term):
            return 1 if isinstance(term, str) else (
                b06_leaf_count(term[0]) + b06_leaf_count(term[1])
            )

        suffix_hole = "h"
        source_core = b06_active((b06_tower(1), b06_frame(0)))
        source = (source_core, suffix_hole)
        target_core = b06_active(b06_payload(0, 0, "S"))
        target = (target_core, suffix_hole)
        payload = (b06_tower(1), b06_frame(0))
        x = (b06_tower(3), payload)
        z = ((b06_tower(0), b06_frame(0)), x)
        y = ((b06_tower(1), payload), x)
        endpoint_core = (((((B_term, x), (B_term, x)), (b06_tower(1), x)), z), y)
        endpoint = (endpoint_core, suffix_hole)

        intermediates = [source]
        addresses = []
        current = source
        for _ in range(6):
            current, address = b06_lo_step(current)
            if address is None:
                raise SystemExit("positive B06 instance unexpectedly became normal")
            addresses.append(address)
            intermediates.append(current)
        if current != endpoint:
            raise SystemExit("six-step LO replay disagrees with cited endpoint formula")

        def n095_descriptor(term):
            _head, args = b06_spine(term)
            first_summary = evaluate_term(args[0]) if args else None
            first_arity = min(4, len(b06_spine(args[0])[1])) if args else None
            return evaluate_term(term), first_summary, min(4, len(args)), first_arity

        target_g_desc = g_descriptor(target)
        target_n095_desc = n095_descriptor(target)
        print(f"b06_positive_instance_source_leaves={b06_leaf_count(source)}")
        print(f"b06_positive_instance_endpoint_leaves={b06_leaf_count(endpoint)}")
        print(f"b06_positive_instance_target_leaves={b06_leaf_count(target)}")
        print(f"b06_positive_instance_LO_addresses={addresses}")
        print(f"b06_positive_instance_NR095_target_descriptor={target_n095_desc}")
        print(f"b06_positive_instance_G_only_target_descriptor={target_g_desc}")
        for index, term in enumerate(intermediates):
            print(
                f"b06_positive_instance_step_{index}_NR095_equals_target="
                f"{n095_descriptor(term) == target_n095_desc}"
            )
            print(
                f"b06_positive_instance_step_{index}_G_only_equals_target="
                f"{g_descriptor(term) == target_g_desc}"
            )
        print(f"b06_positive_instance_source={render(source)}")
        print(f"b06_positive_instance_endpoint={render(endpoint)}")
        print(f"b06_positive_instance_target={render(target)}")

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

if "--audit-b06-corrected-seventh-residuals" in sys.argv:
    # The first pass instantiates C-R060's generic redex shapes and checks
    # their exact root contracta. The second pass separately samples actual
    # strict-LO prefixes from the B06 active-stack grammar.
    B_term = ("S", "S")

    def residual_tower(n):
        if n == 0:
            return (("S", B_term), B_term)
        return (B_term, residual_tower(n - 1))

    def residual_frame(n):
        return (("S", residual_tower(n)), residual_tower(n + 1))

    def residual_stack(levels, base):
        for level in reversed(levels):
            base = (residual_tower(level), base)
        return base

    def apply_suffix(term, suffix):
        for argument in suffix:
            term = (term, argument)
        return term

    def residual_root_contract(term):
        head, args = spine(term)
        if head != "S" or len(args) < 3:
            return None
        result = ((args[0], args[2]), (args[1], args[2]))
        for argument in args[3:]:
            result = (result, argument)
        return result

    def n095_descriptor(term):
        _head, args = spine(term)
        first = args[0] if args else None
        first_state = evaluate_term(first) if first is not None else None
        first_arity = min(4, len(spine(first)[1])) if first is not None else None
        return (
            evaluate_term(term), first_state, min(4, len(args)), first_arity
        )

    inners = {
        "S": "S",
        "hole": "h",
        "B": B_term,
        "tower0": residual_tower(0),
        "tower1": residual_tower(1),
        "frame0": residual_frame(0),
        "stack0_frame0": residual_stack([0], residual_frame(0)),
        "stack1_frame0": residual_stack([1], residual_frame(0)),
    }
    residual_results = []
    for kind in ("positive", "zero"):
        for inner_name, inner in inners.items():
            for suffix_count in range(4):
                suffix = ["h"] * suffix_count
                if kind == "positive":
                    for level in (0, 1, 2):
                        source_core = (("S", "S"), residual_tower(level))
                        source_core = (source_core, inner)
                        target_core = (("S", inner),
                                       (residual_tower(level), inner))
                        source = apply_suffix(source_core, suffix)
                        target = apply_suffix(target_core, suffix)
                        successor = residual_root_contract(source)
                        if successor != target:
                            raise SystemExit(
                                "positive corrected residual contract mismatch"
                            )
                        source_desc = n095_descriptor(source)
                        target_desc = n095_descriptor(target)
                        residual_results.append(
                            (kind, level, inner_name, suffix_count,
                             source_desc, target_desc)
                        )
                else:
                    source_core = (("S", B_term), B_term)
                    source_core = (source_core, inner)
                    target_core = ((B_term, inner), (B_term, inner))
                    source = apply_suffix(source_core, suffix)
                    target = apply_suffix(target_core, suffix)
                    successor = residual_root_contract(source)
                    if successor != target:
                        raise SystemExit(
                            "zero corrected residual contract mismatch"
                        )
                    source_desc = n095_descriptor(source)
                    target_desc = n095_descriptor(target)
                    residual_results.append(
                        (kind, None, inner_name, suffix_count,
                         source_desc, target_desc)
                    )
    collisions = [
        row for row in residual_results if row[4] == row[5]
    ]
    print(f"b06_corrected_residual_cases={len(residual_results)}")
    print(f"b06_corrected_residual_descriptor_collisions={len(collisions)}")
    for row in collisions:
        kind, level, inner_name, suffix_count, source_desc, target_desc = row
        print(
            f"collision kind={kind} level={level} inner={inner_name} "
            f"suffix={suffix_count} descriptor={source_desc}"
        )
    for kind in ("positive", "zero"):
        separated = next(
            row for row in residual_results
            if row[0] == kind and row[4] != row[5]
        )
        print(
            f"separated_example kind={kind} level={separated[1]} "
            f"inner={separated[2]} suffix={separated[3]} "
            f"source_desc={separated[4]} target_desc={separated[5]}"
        )

    def exact_lo_step(term):
        if isinstance(term, str):
            return None, None
        head, args = spine(term)
        if head == "S" and len(args) >= 3:
            result = ((args[0], args[2]), (args[1], args[2]))
            for argument in args[3:]:
                result = (result, argument)
            return result, "L" * (len(args) - 3)
        next_left, address = exact_lo_step(term[0])
        if address is not None:
            return (next_left, term[1]), "L" + address
        next_right, address = exact_lo_step(term[1])
        if address is not None:
            return (term[0], next_right), "R" + address
        return None, None

    def actual_frame(label):
        return (("S", residual_tower(label)), residual_tower(label + 1))

    def actual_active(payload):
        return ((residual_tower(2), payload),
                (residual_tower(3), payload))

    actual_stacks = (
        [1], [2], [1, 0], [1, 1], [2, 0], [2, 1],
        [1, 0, 1], [1, 1, 0], [2, 2],
    )
    actual_results = []
    for levels in actual_stacks:
        for frame_label in range(3):
            payload = residual_stack(levels, actual_frame(frame_label))
            for suffix_count in range(3):
                state = apply_suffix(
                    actual_active(payload), ["h"] * suffix_count
                )
                addresses = []
                for _ in range(6):
                    state, address = exact_lo_step(state)
                    if address is None:
                        raise SystemExit(
                            "sampled positive B06 trace stopped before step 6"
                        )
                    addresses.append(address)
                before_seventh = state
                successor, seventh_address = exact_lo_step(before_seventh)
                if seventh_address is None:
                    raise SystemExit(
                        "sampled positive B06 trace has no seventh step"
                    )
                actual_results.append((
                    levels, frame_label, suffix_count, addresses,
                    n095_descriptor(before_seventh),
                    n095_descriptor(successor),
                ))
    actual_collisions = [row for row in actual_results if row[4] == row[5]]
    print(f"actual_positive_b06_traces={len(actual_results)}")
    print(f"actual_positive_b06_sixth_to_seventh_collisions="
          f"{len(actual_collisions)}")
    for row in actual_collisions:
        print(
            f"actual_collision levels={row[0]} frame={row[1]} "
            f"suffix={row[2]} addresses={row[3]} descriptor={row[4]}"
        )
    separated_actual = next(
        row for row in actual_results if row[4] != row[5]
    )
    print(
        f"actual_separated_example levels={separated_actual[0]} "
        f"frame={separated_actual[1]} suffix={separated_actual[2]} "
        f"addresses={separated_actual[3]} "
        f"sixth={separated_actual[4]} seventh={separated_actual[5]}"
    )

    # Resolve cross-lane request C-Q010 at one exact arbitrary-tail point.
    # The N-R095 carrier intentionally identifies all hole labels as `h`.
    def actual_payload_counter(counter, frame_level, seed):
        return ((residual_tower(counter),
                 ("S", actual_frame(frame_level))), seed)

    levels = [1, 0]
    frame_label = 0
    predecessor = 0
    suffix = ["h", "h"]
    frame = actual_frame(frame_label)
    payload = residual_stack(levels, frame)
    source = apply_suffix(actual_active(payload), suffix)
    seventh_trace = source
    sixth_trace = None
    trace_addresses = []
    for step_index in range(7):
        seventh_trace, address = exact_lo_step(seventh_trace)
        if address is None:
            raise SystemExit("C-Q010 trace stopped before seventh step")
        trace_addresses.append(address)
        if step_index == 5:
            sixth_trace = seventh_trace

    x = (residual_tower(3), payload)
    tail_stack = residual_stack([0], frame)
    rest_stack = frame
    z = ((residual_tower(predecessor), tail_stack), x)
    y = ((residual_tower(1), payload), x)
    expected_sixth = apply_suffix(
        ((((("S", (B_term, rest_stack)),
            (rest_stack, (B_term, rest_stack))), x), z), y),
        suffix,
    )
    expected_seventh = apply_suffix(
        (((B_term, rest_stack), x),
         ((rest_stack, (B_term, rest_stack)), x)),
        [z, y] + suffix,
    )
    target = apply_suffix(
        actual_active(actual_payload_counter(0, 0, "S")), suffix
    )
    if sixth_trace != expected_sixth:
        raise SystemExit("C-Q010 sixth trace disagrees with the C-R058 formula")
    if seventh_trace != expected_seventh:
        raise SystemExit("C-Q010 seventh trace disagrees with the C-R061 formula")
    seventh_descriptor = n095_descriptor(seventh_trace)
    target_descriptor = n095_descriptor(target)
    print(f"c_q010_seventh_addresses={trace_addresses}")
    print("c_q010_endpoint_matches_c_r061_constructor=True")
    print(f"c_q010_seventh_term_equals_target={seventh_trace == target}")
    print(f"c_q010_seventh_NR095_equals_target="
          f"{seventh_descriptor == target_descriptor}")
    print(f"c_q010_seventh_NR095={seventh_descriptor}")
    print(f"c_q010_target_NR095={target_descriptor}")

    @lru_cache(maxsize=None)
    def all_direct_reducts(term):
        if isinstance(term, str):
            return frozenset()
        reducts = set()
        root = residual_root_contract(term)
        if root is not None:
            reducts.add(root)
        reducts.update((left, term[1])
                       for left in all_direct_reducts(term[0]))
        reducts.update((term[0], right)
                       for right in all_direct_reducts(term[1]))
        return frozenset(reducts)

    endpoint_successors = frozenset(
        n095_descriptor(reduct) for reduct in all_direct_reducts(seventh_trace)
    )
    target_successors = frozenset(
        n095_descriptor(reduct) for reduct in all_direct_reducts(target)
    )
    endpoint_only = endpoint_successors - target_successors
    target_only = target_successors - endpoint_successors
    expected_endpoint_only = frozenset({((31, 1 << 48), (15, 0), 4, 3)})
    expected_target_only = frozenset({((31, 1 << 48), (21, 0), 4, 4)})
    if (len(all_direct_reducts(seventh_trace)) != 19 or
            len(all_direct_reducts(target)) != 4 or
            endpoint_only != expected_endpoint_only or
            target_only != expected_target_only):
        raise SystemExit("C-Q010 one-neighborhood profile failed to separate")
    print(f"c_q010_endpoint_direct_reduct_count="
          f"{len(all_direct_reducts(seventh_trace))}")
    print(f"c_q010_target_direct_reduct_count="
          f"{len(all_direct_reducts(target))}")
    print(f"c_q010_successor_descriptor_sets_equal="
          f"{endpoint_successors == target_successors}")
    print(f"c_q010_endpoint_only_successor_descriptors="
          f"{sorted(endpoint_only)}")
    print(f"c_q010_target_only_successor_descriptors="
          f"{sorted(target_only)}")

    def left_s_update(signature):
        state, _first_state, root_arity, _first_arity = signature
        return (app((0, 0), state), state, 1, root_arity)

    def left_s_update_q(profile):
        state, successors = profile
        return (left_s_update(state),
                frozenset(left_s_update(item) for item in successors))

    endpoint_q = (seventh_descriptor, endpoint_successors)
    target_q = (target_descriptor, target_successors)
    endpoint_wrapped, target_wrapped = seventh_trace, target
    for depth in range(3):
        actual_endpoint_q = (
            n095_descriptor(endpoint_wrapped),
            frozenset(n095_descriptor(item)
                      for item in all_direct_reducts(endpoint_wrapped)),
        )
        actual_target_q = (
            n095_descriptor(target_wrapped),
            frozenset(n095_descriptor(item)
                      for item in all_direct_reducts(target_wrapped)),
        )
        if actual_endpoint_q != endpoint_q or actual_target_q != target_q:
            raise SystemExit("left-S Q-profile covariance check failed")
        endpoint_wrapped = ("S", endpoint_wrapped)
        target_wrapped = ("S", target_wrapped)
        endpoint_q = left_s_update_q(endpoint_q)
        target_q = left_s_update_q(target_q)

    endpoint_q = (seventh_descriptor, endpoint_successors)
    target_q = (target_descriptor, target_successors)
    pair_orbit = []
    pair_seen = {}
    for depth in range(64):
        pair = (endpoint_q, target_q)
        if pair in pair_seen:
            cycle_start = pair_seen[pair]
            break
        pair_seen[pair] = depth
        pair_orbit.append((depth, endpoint_q == target_q))
        endpoint_q = left_s_update_q(endpoint_q)
        target_q = left_s_update_q(target_q)
    else:
        cycle_start = None
    if (len(pair_orbit) < 3 or pair_orbit[0][1] or
            not pair_orbit[1][1] or not pair_orbit[2][1]):
        raise SystemExit("C-Q010 wrapped Q-profile orbit changed")
    print(f"c_q010_wrapped_q_pair_orbit={pair_orbit}")
    print("c_q010_wrapped_q_collision_from_depth1=True")
    print(f"c_q010_wrapped_q_cycle_start={cycle_start}")
    if cycle_start is not None:
        print(f"c_q010_wrapped_q_period={len(pair_orbit) - cycle_start}")

    @lru_cache(maxsize=None)
    def exact_q_profile(term):
        return (
            n095_descriptor(term),
            frozenset(n095_descriptor(item)
                      for item in all_direct_reducts(term)),
        )

    @lru_cache(maxsize=None)
    def exact_q2_profile(term):
        return (
            exact_q_profile(term),
            frozenset(exact_q_profile(item)
                      for item in all_direct_reducts(term)),
        )

    def left_s_update_q2(profile):
        current, successors = profile
        return (
            left_s_update_q(current),
            frozenset(left_s_update_q(item) for item in successors),
        )

    endpoint_q2 = exact_q2_profile(seventh_trace)
    target_q2 = exact_q2_profile(target)
    endpoint_wrapped, target_wrapped = seventh_trace, target
    for depth in range(3):
        if (exact_q2_profile(endpoint_wrapped) != endpoint_q2 or
                exact_q2_profile(target_wrapped) != target_q2):
            raise SystemExit("left-S Q2-profile covariance check failed")
        endpoint_wrapped = ("S", endpoint_wrapped)
        target_wrapped = ("S", target_wrapped)
        endpoint_q2 = left_s_update_q2(endpoint_q2)
        target_q2 = left_s_update_q2(target_q2)

    endpoint_q2 = exact_q2_profile(seventh_trace)
    target_q2 = exact_q2_profile(target)
    q2_pair_orbit = []
    q2_pair_seen = {}
    for depth in range(64):
        pair = (endpoint_q2, target_q2)
        if pair in q2_pair_seen:
            q2_cycle_start = q2_pair_seen[pair]
            break
        q2_pair_seen[pair] = depth
        q2_pair_orbit.append((depth, endpoint_q2 == target_q2))
        endpoint_q2 = left_s_update_q2(endpoint_q2)
        target_q2 = left_s_update_q2(target_q2)
    else:
        q2_cycle_start = None
    if (len(q2_pair_orbit) < 3 or q2_pair_orbit[0][1] or
            not q2_pair_orbit[1][1] or not q2_pair_orbit[2][1]):
        raise SystemExit("C-Q010 wrapped Q2-profile orbit changed")
    print(f"c_q010_wrapped_q2_pair_orbit={q2_pair_orbit}")
    print(f"c_q010_wrapped_q2_cycle_start={q2_cycle_start}")
    if q2_cycle_start is not None:
        print(f"c_q010_wrapped_q2_period="
              f"{len(q2_pair_orbit) - q2_cycle_start}")

    @lru_cache(maxsize=None)
    def exact_q3_profile(term):
        return (
            exact_q2_profile(term),
            frozenset(exact_q2_profile(item)
                      for item in all_direct_reducts(term)),
        )

    def left_s_update_q3(profile):
        current, successors = profile
        return (
            left_s_update_q2(current),
            frozenset(left_s_update_q2(item) for item in successors),
        )

    endpoint_q3 = exact_q3_profile(seventh_trace)
    target_q3 = exact_q3_profile(target)
    endpoint_wrapped, target_wrapped = seventh_trace, target
    for depth in range(3):
        if (exact_q3_profile(endpoint_wrapped) != endpoint_q3 or
                exact_q3_profile(target_wrapped) != target_q3):
            raise SystemExit("left-S Q3-profile covariance check failed")
        endpoint_wrapped = ("S", endpoint_wrapped)
        target_wrapped = ("S", target_wrapped)
        endpoint_q3 = left_s_update_q3(endpoint_q3)
        target_q3 = left_s_update_q3(target_q3)

    endpoint_q3 = exact_q3_profile(seventh_trace)
    target_q3 = exact_q3_profile(target)
    q3_pair_orbit = []
    q3_pair_seen = {}
    for depth in range(64):
        pair = (endpoint_q3, target_q3)
        if pair in q3_pair_seen:
            q3_cycle_start = q3_pair_seen[pair]
            break
        q3_pair_seen[pair] = depth
        q3_pair_orbit.append((depth, endpoint_q3 == target_q3))
        endpoint_q3 = left_s_update_q3(endpoint_q3)
        target_q3 = left_s_update_q3(target_q3)
    else:
        q3_cycle_start = None
    if (len(q3_pair_orbit) < 3 or q3_pair_orbit[0][1] or
            not q3_pair_orbit[1][1] or not q3_pair_orbit[2][1]):
        raise SystemExit("C-Q010 wrapped Q3-profile orbit changed")
    print(f"c_q010_wrapped_q3_pair_orbit={q3_pair_orbit}")
    print(f"c_q010_wrapped_q3_cycle_start={q3_cycle_start}")
    if q3_cycle_start is not None:
        print(f"c_q010_wrapped_q3_period="
              f"{len(q3_pair_orbit) - q3_cycle_start}")

    # Canonicalize the nested Q3 values before building Q4 successor sets.
    # Equality of these ids is exactly equality of the underlying immutable
    # profiles; this avoids repeatedly hashing large recursively nested tuples.
    q3_profile_to_id = {}
    q3_profiles_by_id = []

    def intern_q3_profile(profile):
        profile_id = q3_profile_to_id.get(profile)
        if profile_id is None:
            profile_id = len(q3_profiles_by_id)
            q3_profile_to_id[profile] = profile_id
            q3_profiles_by_id.append(profile)
        return profile_id

    @lru_cache(maxsize=None)
    def exact_q4_profile(term):
        return (
            intern_q3_profile(exact_q3_profile(term)),
            frozenset(intern_q3_profile(exact_q3_profile(item))
                      for item in all_direct_reducts(term)),
        )

    def left_s_update_q4(profile):
        current, successors = profile
        return (
            intern_q3_profile(
                left_s_update_q3(q3_profiles_by_id[current])),
            frozenset(intern_q3_profile(
                left_s_update_q3(q3_profiles_by_id[item]))
                      for item in successors),
        )

    endpoint_q4 = exact_q4_profile(seventh_trace)
    target_q4 = exact_q4_profile(target)
    endpoint_wrapped, target_wrapped = seventh_trace, target
    for depth in range(3):
        if (exact_q4_profile(endpoint_wrapped) != endpoint_q4 or
                exact_q4_profile(target_wrapped) != target_q4):
            raise SystemExit("left-S Q4-profile covariance check failed")
        endpoint_wrapped = ("S", endpoint_wrapped)
        target_wrapped = ("S", target_wrapped)
        endpoint_q4 = left_s_update_q4(endpoint_q4)
        target_q4 = left_s_update_q4(target_q4)

    endpoint_q4 = exact_q4_profile(seventh_trace)
    target_q4 = exact_q4_profile(target)
    q4_pair_orbit = []
    q4_pair_seen = {}
    for depth in range(64):
        pair = (endpoint_q4, target_q4)
        if pair in q4_pair_seen:
            q4_cycle_start = q4_pair_seen[pair]
            break
        q4_pair_seen[pair] = depth
        q4_pair_orbit.append((depth, endpoint_q4 == target_q4))
        endpoint_q4 = left_s_update_q4(endpoint_q4)
        target_q4 = left_s_update_q4(target_q4)
    else:
        q4_cycle_start = None
    print(f"c_q010_wrapped_q4_pair_orbit={q4_pair_orbit}")
    print(f"c_q010_wrapped_q4_cycle_start={q4_cycle_start}")
    if q4_cycle_start is not None:
        print(f"c_q010_wrapped_q4_period="
              f"{len(q4_pair_orbit) - q4_cycle_start}")

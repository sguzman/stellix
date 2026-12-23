"""Exact bounded common-reduct screen for the N-R190 B10 terms.

The search enumerates every contextual S redex and successor from each named
root through depth seven. It tests only for a shared exact reduct between the
four roots; an empty finite intersection is not a non-joinability or Pre*(G)
proof. All per-root guards must remain inactive for the asserted result.
"""

from collections import deque

S = "S"
H = "H"
MAX_DEPTH = 7
MAX_STATES = 256
MAX_EDGES = 1800
MAX_LEAVES = 4096


def app(left, right):
    return (left, right)


def leaves(term):
    if term in (S, H):
        return 1
    return leaves(term[0]) + leaves(term[1])


def hole_count(term):
    if term == S:
        return 0
    if term == H:
        return 1
    return hole_count(term[0]) + hole_count(term[1])


def root_redex_arguments(term):
    if not isinstance(term, tuple):
        return None
    left, third = term
    if not isinstance(left, tuple):
        return None
    left_left, second = left
    if not isinstance(left_left, tuple):
        return None
    head, first = left_left
    if head != S:
        return None
    return first, second, third


def contextual_redexes(term, prefix=""):
    found = []
    if root_redex_arguments(term) is not None:
        found.append(prefix)
    if isinstance(term, tuple):
        found.extend(contextual_redexes(term[0], prefix + "L"))
        found.extend(contextual_redexes(term[1], prefix + "R"))
    return found


def contract_root(term):
    arguments = root_redex_arguments(term)
    if arguments is None:
        raise ValueError("contract_root received a non-redex")
    first, second, third = arguments
    return app(app(first, third), app(second, third))


def contract_at(term, address):
    if not address:
        return contract_root(term)
    if not isinstance(term, tuple):
        raise ValueError("redex address runs past a leaf")
    if address[0] == "L":
        return app(contract_at(term[0], address[1:]), term[1])
    return app(term[0], contract_at(term[1], address[1:]))


def erase_holes(term):
    if term in (S, H):
        return S
    return app(erase_holes(term[0]), erase_holes(term[1]))


def single_hole_projections(term, prefix=""):
    if term == H:
        return [(prefix, H)]
    if term == S:
        return []
    left = [
        (path, app(projected, erase_holes(term[1])))
        for path, projected in single_hole_projections(term[0], prefix + "L")
    ]
    right = [
        (path, app(erase_holes(term[0]), projected))
        for path, projected in single_hole_projections(term[1], prefix + "R")
    ]
    return left + right


def exact_reduct_ball(root):
    seen = {root: (0, ())}
    queue = deque([root])
    edge_count = 0

    while queue:
        term = queue.popleft()
        depth, path = seen[term]
        if depth == MAX_DEPTH:
            continue

        for address in contextual_redexes(term):
            edge_count += 1
            if edge_count > MAX_EDGES:
                raise SystemExit("per-root contextual-edge guard fired")
            successor = contract_at(term, address)
            if leaves(successor) > MAX_LEAVES:
                raise SystemExit("per-term leaf guard fired")
            if successor not in seen:
                if len(seen) >= MAX_STATES:
                    raise SystemExit("per-root distinct-term guard fired")
                seen[successor] = (depth + 1, path + (address,))
                queue.append(successor)

    levels = tuple(
        sum(1 for depth, _path in seen.values() if depth == k)
        for k in range(MAX_DEPTH + 1)
    )
    return seen, edge_count, levels


def main():
    f3_a = app(app(S, S), S)
    f3_p = app(app(S, f3_a), S)
    f3_d = app(app(S, f3_p), app(S, H))
    seed = app(app(app(S, app(S, S)), S), f3_d)
    seed_with_s = app(seed, S)

    seed_with_s_contractum = contract_at(seed_with_s, "L")
    projections = single_hole_projections(seed_with_s_contractum)
    if tuple(path for path, _term in projections) != ("LLRRR", "LRRRR"):
        raise SystemExit("unexpected N-R190 occurrence-projection paths")

    roots = {
        "f3Seed": seed,
        "f3Seed_S": seed_with_s,
        "second_factor": projections[0][1],
        "third_factor": projections[1][1],
    }
    balls = {}
    for name, term in roots.items():
        ball, edges, levels = exact_reduct_ball(term)
        balls[name] = ball
        print(
            f"{name}: levels={levels} states={len(ball)} "
            f"contextual_edges={edges}"
        )

    pairwise_common = []
    names = tuple(roots)
    for i, left_name in enumerate(names):
        for right_name in names[i + 1:]:
            common = set(balls[left_name]).intersection(balls[right_name])
            if common:
                witness = min(
                    common,
                    key=lambda term: (
                        balls[left_name][term][0] + balls[right_name][term][0]
                    ),
                )
                left_depth, left_path = balls[left_name][witness]
                right_depth, right_path = balls[right_name][witness]
                pairwise_common.append(
                    (left_name, right_name, left_depth, left_path,
                     right_depth, right_path, leaves(witness),
                     hole_count(witness))
                )

    expected_levels = {
        "f3Seed": (1, 1, 1, 1, 1, 1, 1, 1),
        "f3Seed_S": (1, 1, 1, 2, 3, 6, 13, 30),
        "second_factor": (1, 1, 2, 3, 6, 13, 30, 71),
        "third_factor": (1, 1, 2, 3, 6, 13, 30, 71),
    }
    for name, expected in expected_levels.items():
        actual = tuple(
            sum(1 for depth, _path in balls[name].values() if depth == k)
            for k in range(MAX_DEPTH + 1)
        )
        if actual != expected:
            raise SystemExit(f"unexpected {name} depth profile: {actual}")
    if pairwise_common:
        raise SystemExit(f"found an unexpected bounded common reduct: {pairwise_common}")

    print(f"pairwise_common_reducts={tuple(pairwise_common)}")
    print(
        "all six pairwise intersections of complete depth-seven "
        "reduct balls are empty"
    )
    print("all assertions passed")


if __name__ == "__main__":
    main()

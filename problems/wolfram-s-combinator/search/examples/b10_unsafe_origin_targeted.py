"""Capped targeted search for an S hole-first/second-argument redex in B10 factors.

Any reachable `S H y z` or `S x H z` redex contracts to an Unsafe template, which
refutes Pre*(G) by the existing protectedness theorem. This searches only the
two N-R190 occurrence projections, stops at depth 15, and has strict state,
edge, leaf, memory, and CPU caps. It is not a full seed-cone enumeration.
"""

S = "S"
H = "H"
MAX_DEPTH = 15
MAX_STATES = 512
MAX_EDGES = 8192
MAX_SINGLE_LEAVES = 4096
MAX_TOTAL_LEAVES = 100_000


def app(left, right):
    return left, right


def leaves(term):
    if term in (S, H):
        return 1
    return leaves(term[0]) + leaves(term[1])


def hole_paths(term, prefix=""):
    if term == H:
        return (prefix,)
    if term == S:
        return ()
    return hole_paths(term[0], prefix + "L") + hole_paths(term[1], prefix + "R")


def left_spine_arguments(term):
    arguments = []
    while isinstance(term, tuple):
        arguments.append(term[1])
        term = term[0]
    return term, tuple(reversed(arguments))


def root_redex_arguments(term):
    if not isinstance(term, tuple):
        return None
    left, third = term
    if not isinstance(left, tuple):
        return None
    left2, second = left
    if not isinstance(left2, tuple):
        return None
    head, first = left2
    return (first, second, third) if head == S else None


def all_redexes(term, prefix=""):
    found = []
    arguments = root_redex_arguments(term)
    if arguments is not None:
        found.append((prefix, arguments))
    if isinstance(term, tuple):
        found.extend(all_redexes(term[0], prefix + "L"))
        found.extend(all_redexes(term[1], prefix + "R"))
    return found


def contract_root(term):
    arguments = root_redex_arguments(term)
    if arguments is None:
        raise ValueError("not a root redex")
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


def unsafe(term):
    if term in (S, H):
        return False
    return term[0] == H or unsafe(term[0]) or unsafe(term[1])


def erase_holes(term):
    if term in (S, H):
        return S
    return app(erase_holes(term[0]), erase_holes(term[1]))


def single_hole_projections(term, prefix=""):
    if term == H:
        return [(prefix, H)]
    if term == S:
        return []
    left = [(path, app(projected, erase_holes(term[1])))
            for path, projected in single_hole_projections(term[0], prefix + "L")]
    right = [(path, app(erase_holes(term[0]), projected))
             for path, projected in single_hole_projections(term[1], prefix + "R")]
    return left + right


f3_a = app(app(S, S), S)
f3_p = app(app(S, f3_a), S)
f3_d = app(app(S, f3_p), app(S, H))
f3_seed = app(app(app(S, app(S, S)), S), f3_d)
source = app(f3_seed, S)
seed_step = contract_at(source, "L")
roots = single_hole_projections(seed_step)
expected_roots = ("LLRRR", "LRRRR")
if tuple(path for path, _ in roots) != expected_roots:
    raise SystemExit(f"unexpected N-R190 projections: {tuple(path for path, _ in roots)}")

stack = [(path, term, 0, ()) for path, term in roots]
visited = {(path, term) for path, term in roots}
total_leaves = sum(leaves(term) for _, term in roots)
edges = 0
depth_counts = {0: len(roots)}
max_processed_depth = 0
found = None
cap_reason = None

while stack and found is None and cap_reason is None:
    origin, term, depth, history = stack.pop()
    max_processed_depth = max(max_processed_depth, depth)
    successors = []
    # Reverse push order makes the original root/left/right redex preorder
    # the depth-first priority, following strict LO before alternatives.
    for address, arguments in reversed(all_redexes(term)):
        edges += 1
        if edges > MAX_EDGES:
            cap_reason = "edge-cap"
            break
        if arguments[0] == H or arguments[1] == H:
            danger_slot = "a" if arguments[0] == H else "b"
            successor = contract_at(term, address)
            if not unsafe(successor):
                raise SystemExit("hole-first/second redex failed to create Unsafe")
            found = (origin, depth, history, address, danger_slot,
                     leaves(term), leaves(successor))
            break
        if depth >= MAX_DEPTH:
            continue
        successor = contract_at(term, address)
        size = leaves(successor)
        if size > MAX_SINGLE_LEAVES:
            cap_reason = "single-term-leaf-cap"
            break
        next_depth = depth + 1
        dangerous_successor = next(
            ((danger_address, danger_arguments)
             for danger_address, danger_arguments in all_redexes(successor)
             if danger_arguments[0] == H or danger_arguments[1] == H),
            None,
        )
        if dangerous_successor is not None:
            danger_address, danger_arguments = dangerous_successor
            danger_slot = "a" if danger_arguments[0] == H else "b"
            unsafe_target = contract_at(successor, danger_address)
            if not unsafe(unsafe_target):
                raise SystemExit("dangerous successor redex failed to create Unsafe")
            found = (origin, next_depth, history + (address,), danger_address,
                     danger_slot, size, leaves(unsafe_target))
            break
        key = (origin, successor)
        if key in visited:
            continue
        if len(visited) >= MAX_STATES:
            cap_reason = "state-cap"
            break
        if total_leaves + size > MAX_TOTAL_LEAVES:
            cap_reason = "total-leaf-cap"
            break
        visited.add(key)
        total_leaves += size
        depth_counts[next_depth] = depth_counts.get(next_depth, 0) + 1
        successors.append((origin, successor, next_depth, history + (address,)))
    stack.extend(successors)

print(f"roots={[(path, leaves(term)) for path, term in roots]}")
print(f"limits=depth:{MAX_DEPTH} states:{MAX_STATES} edges:{MAX_EDGES} "
      f"single_leaves:{MAX_SINGLE_LEAVES} total_leaves:{MAX_TOTAL_LEAVES}")
print(f"visited={len(visited)} edges={edges} total_leaves={total_leaves} "
      f"max_processed_depth={max_processed_depth} depth_counts={depth_counts} "
      f"cap={cap_reason} strategy=depth-first-root-left-right")
if found is not None:
    print(f"dangerous_redex_witness={found}")
else:
    print(f"dangerous_redex_witness=None complete_within_depth={not stack and cap_reason is None}")

"""Bounded exact reduction cone audit for the B10 term f3Seed S.

Enumerates native redex choices from f3Seed S, with a depth and leaf guard.
This is finite corroboration only; a miss does not prove non-reachability.
"""

from collections import deque
from pathlib import Path
import re


FOUNDATION = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = FOUNDATION.read_text()


def read_rows(name):
    match = re.search(r"def " + name + r"\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
    if match is None:
        raise SystemExit(f"could not locate {name}")
    return [
        [int(value) for value in re.findall(r"\d+", row)]
        for row in re.findall(r"#\[([^\]]*)\]", match.group(1))
    ]


f3 = read_rows("f3Table")
g = read_rows("gTable")
mask_match = re.search(
    r"^abbrev gAccept\b.*?\((\d+)\s*:\s*Nat\)", source, re.M
)
if mask_match is None:
    raise SystemExit("could not locate gAccept")
g_accept = int(mask_match.group(1))

S = "S"
H = "H"


def app(left, right):
    return left, right


def eval_pair(term):
    if term == S:
        return 0, 0
    if term == H:
        return 1, 1
    left, right = eval_pair(term[0]), eval_pair(term[1])
    return f3[left[0]][right[0]], g[left[1]][right[1]]


def leaf_count(term):
    if term in (S, H):
        return 1
    return leaf_count(term[0]) + leaf_count(term[1])


def hole_count(term):
    if term == H:
        return 1
    if term == S:
        return 0
    return hole_count(term[0]) + hole_count(term[1])


def root_contractum(term):
    if not isinstance(term, tuple):
        return None
    left, third = term
    if (not isinstance(left, tuple) or not isinstance(left[0], tuple)
            or left[0][0] != S):
        return None
    first, second = left[0][1], left[1]
    return app(app(first, third), app(second, third))


def redex_addresses(term, prefix=""):
    addresses = [prefix] if root_contractum(term) is not None else []
    if isinstance(term, tuple):
        addresses.extend(redex_addresses(term[0], prefix + "L"))
        addresses.extend(redex_addresses(term[1], prefix + "R"))
    return addresses


def contract_at(term, address):
    if not address:
        result = root_contractum(term)
        if result is None:
            raise ValueError("address is not a redex")
        return result
    if not isinstance(term, tuple):
        raise ValueError("address runs past a leaf")
    if address[0] == "L":
        return app(contract_at(term[0], address[1:]), term[1])
    return app(term[0], contract_at(term[1], address[1:]))


f3_a = app(app(S, S), S)
f3_p = app(app(S, f3_a), S)
f3_d = app(app(S, f3_p), app(S, H))
f3_seed = app(app(app(S, app(S, S)), S), f3_d)
start = app(f3_seed, S)

depth_limit = 15
leaf_guard = 4096
queue = deque([(start, 0)])
depth = {start: 0}
parent = {start: None}
depth_counts = [0] * (depth_limit + 1)
redex_edges = 0
guard_skips = 0
found = None
states = set()
max_leaves = 0
max_holes = 0

while queue:
    term, current_depth = queue.popleft()
    depth_counts[current_depth] += 1
    state = eval_pair(term)
    states.add(state)
    max_leaves = max(max_leaves, leaf_count(term))
    max_holes = max(max_holes, hole_count(term))
    if (g_accept >> state[1]) & 1:
        found = (term, current_depth, state, leaf_count(term), hole_count(term))
        break
    if current_depth == depth_limit:
        continue
    for address in redex_addresses(term):
        redex_edges += 1
        target = contract_at(term, address)
        if leaf_count(target) > leaf_guard:
            guard_skips += 1
            continue
        if target not in depth:
            depth[target] = current_depth + 1
            parent[target] = (term, address)
            queue.append((target, current_depth + 1))

if found is None and (states != {(3, 3)} or guard_skips):
    raise SystemExit(f"unexpected bounded cone: states={states}, guard={guard_skips}")

print(f"start_state={eval_pair(start)} holes={hole_count(start)} leaves={leaf_count(start)}")
print(f"depth_limit={depth_limit} leaf_guard={leaf_guard}")
print(f"distinct_terms={len(depth)} depth_counts={depth_counts}")
print(f"redex_edges={redex_edges} leaf_guard_skips={guard_skips}")
print(f"max_leaves={max_leaves} max_holes={max_holes}")
print(f"reachable_product_states={sorted(states)}")
if found is None:
    print("g_accepting_terms=0 complete_frontier=True")
else:
    term, found_depth, found_state, found_leaves, found_holes = found
    path = []
    while parent[term] is not None:
        previous, address = parent[term]
        path.append(address)
        term = previous
    print(f"g_witness={(found_depth, found_state, found_leaves, found_holes)} "
          f"addresses={list(reversed(path))}")

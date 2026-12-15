"""Exact finite-state filter for addresses reachable from f3_seed_right_s.

This combines the N-R165 address over-approximation with the checked-in
F3/G product automata. It computes possible endpoint states at each address
without enumerating syntax trees. Run under the negative-lane resource cap.
"""

from pathlib import Path
import re


FOUNDATION = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = FOUNDATION.read_text()


def read_rows(name, size):
    match = re.search(r"def " + name + r"\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
    if match is None:
        raise SystemExit(f"could not locate {name}")
    rows = [
        [int(value) for value in re.findall(r"\d+", row)]
        for row in re.findall(r"#\[([^\]]*)\]", match.group(1))
    ]
    if len(rows) != size or any(len(row) != size for row in rows):
        raise SystemExit(f"unexpected {name} shape")
    return rows


def read_accept_mask():
    match = re.search(r"^abbrev gAccept\b.*?\((\d+)\s*:\s*Nat\)", source, re.M)
    if match is None:
        raise SystemExit("could not locate gAccept")
    return int(match.group(1))


f3 = read_rows("f3Table", 23)
g = read_rows("gTable", 26)
accept_mask = read_accept_mask()
if accept_mask != 67108855:
    raise SystemExit("gAccept mask differs from the pinned Foundation table")


def product_op(left, right):
    return f3[left[0]][right[0]], g[left[1]][right[1]]


S = "S"
H = "H"


def app(left, right):
    return left, right


def leaf_count(term):
    if term in (S, H):
        return 1
    return leaf_count(term[0]) + leaf_count(term[1])


def hole_paths(term, prefix=""):
    if term == H:
        return (prefix,)
    if term == S:
        return ()
    return hole_paths(term[0], prefix + "L") + hole_paths(term[1], prefix + "R")


def render(term):
    if term in (S, H):
        return term
    return f"({render(term[0])} {render(term[1])})"


# Exact joint states of closed pure-S terms: start at S and close under app.
closed = {(0, 0)}
while True:
    expanded = closed | {
        product_op(left, right) for left in closed for right in closed
    }
    if expanded == closed:
        break
    closed = expanded
if len(closed) != 37:
    raise SystemExit(f"unexpected closed product-state count: {len(closed)}")

# Retain one explicit pure-S witness for each reachable closed product state.
closed_witness = {(0, 0): S}
while True:
    additions = {}
    for left_state, left_term in tuple(closed_witness.items()):
        for right_state, right_term in tuple(closed_witness.items()):
            state = product_op(left_state, right_state)
            if state not in closed_witness and state not in additions:
                additions[state] = app(left_term, right_term)
    if not additions:
        break
    closed_witness.update(additions)
if set(closed_witness) != closed:
    raise SystemExit("closed-state witness construction is incomplete")


def address_images(word):
    yield word
    for i in range(len(word) - 1):
        if word[i:i + 2] == "LR":
            yield word[:i] + "RL" + word[i + 2:]
    for i in range(len(word) - 2):
        if word[i:i + 3] == "LLR":
            yield word[:i] + "LL" + word[i + 3:]


def address_closure(word):
    reached = {word}
    pending = [word]
    while pending:
        current = pending.pop()
        for image in address_images(current):
            if image not in reached:
                reached.add(image)
                pending.append(image)
    return reached


def possible_product_states(address):
    # A hole starts at state (1,1). Build its ancestors from the inside out;
    # every sibling is an arbitrary closed pure-S term.
    states = {(1, 1)}
    for side in reversed(address):
        if side == "L":
            states = {product_op(hole_side, sibling)
                      for hole_side in states for sibling in closed}
        else:
            states = {product_op(sibling, hole_side)
                      for sibling in closed for hole_side in states}
    return states


def possible_product_witnesses(address):
    witnesses = {(1, 1): H}
    for side in reversed(address):
        updated = {}
        for hole_state, hole_term in witnesses.items():
            for sibling_state, sibling_term in closed_witness.items():
                if side == "L":
                    state = product_op(hole_state, sibling_state)
                    term = app(hole_term, sibling_term)
                else:
                    state = product_op(sibling_state, hole_state)
                    term = app(sibling_term, hole_term)
                updated.setdefault(state, term)
        witnesses = updated
    return witnesses


def eval_pair(term):
    if term == S:
        return 0, 0
    if term == H:
        return 1, 1
    return product_op(eval_pair(term[0]), eval_pair(term[1]))


f3_a = app(app(S, S), S)
f3_p = app(app(S, f3_a), S)
f3_d = app(app(S, f3_p), app(S, H))
f3_seed = app(app(app(S, app(S, S)), S), f3_d)
source_term = app(f3_seed, S)
source_state = eval_pair(source_term)
if source_state != (3, 3):
    raise SystemExit(f"unexpected source product state: {source_state}")

source_address = "LRRR"
addresses = sorted(address_closure(source_address))
if addresses != ["LRRR", "RLRR", "RRLR", "RRRL"]:
    raise SystemExit(f"unexpected address closure: {addresses}")

by_address = {word: possible_product_states(word) for word in addresses}
state_counts = {word: len(states) for word, states in by_address.items()}
expected_state_counts = {"LRRR": 4, "RLRR": 6, "RRLR": 11, "RRRL": 1}
if state_counts != expected_state_counts:
    raise SystemExit(f"unexpected address product-state counts: {state_counts}")
compatible = {
    word: sorted(
        pair for pair in states
        if pair[0] == source_state[0]
        and (accept_mask >> pair[1]) & 1
    )
    for word, states in by_address.items()
}
expected_compatible = {
    "LRRR": [(3, 1), (3, 25)],
    "RLRR": [(3, 1), (3, 4), (3, 25)],
    "RRLR": [(3, 1), (3, 4), (3, 13), (3, 18), (3, 25)],
    "RRRL": [],
}
if compatible != expected_compatible:
    raise SystemExit(f"unexpected accepted product states: {compatible}")

# Exhibit one concrete abstractly compatible template, without claiming it is
# reachable from the source term.
candidate_address = "LRRR"
candidate_state = (3, 25)
candidate = possible_product_witnesses(candidate_address)[candidate_state]
if (eval_pair(candidate) != candidate_state
        or hole_paths(candidate) != (candidate_address,)
        or hole_paths(source_term) != (source_address,)
        or leaf_count(candidate) != leaf_count(source_term)
        or candidate == source_term
        or not ((accept_mask >> candidate_state[1]) & 1)):
    raise SystemExit("candidate witness does not pass state/leaf checks")

print(f"closed_joint_states={len(closed)}")
print(f"source_state={source_state}")
print(f"address_closure={addresses}")
print(f"product_state_counts={state_counts}")
print(f"same_f3_and_G_accepted_states={compatible}")
print(f"abstract_candidate_address={candidate_address}")
print(f"abstract_candidate_state={candidate_state}")
print(f"abstract_candidate_leaves={leaf_count(candidate)}")
print(f"abstract_candidate_term={render(candidate)}")
print("all assertions passed")

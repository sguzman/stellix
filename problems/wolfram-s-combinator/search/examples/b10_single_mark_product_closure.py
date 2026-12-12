"""Bounded closure probe for the exact single-hole product summary."""

from collections import deque
from pathlib import Path
import re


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
print(f"seed_context_marked_projection_values={sorted(set(context_marked))}")
print(f"seed_context_all_marked_G_accepting={len(context_accept_all)}")

# Exact bottom-up closure over all templates, with a strict cardinality stop.
states = {(0, 0), (0, 1 << 1)}
frontier = deque(states)
cap = 1000
while frontier:
    current = frontier.popleft()
    for other in tuple(states):
        for result in (app(current, other), app(other, current)):
            if result not in states:
                states.add(result)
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

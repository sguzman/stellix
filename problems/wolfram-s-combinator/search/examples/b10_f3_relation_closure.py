"""Audit the F3 certificate-relation closure starting from context state 3."""

from pathlib import Path
import re


FOUNDATION = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = FOUNDATION.read_text()


def literal_mask(name):
    match = re.search(
        r"(?:def|abbrev) " + re.escape(name)
        + r"\b.*?\((\d+)\s*:\s*Nat\)\.testBit",
        source,
        re.S,
    )
    if match is None:
        raise SystemExit(f"could not locate literal mask for {name}")
    return int(match.group(1))


pair_match = re.search(
    r"def f3PairMask : Array Nat := #\[(.*?)\]", source, re.S
)
if pair_match is None:
    raise SystemExit("could not locate f3PairMask")
pair_masks = [int(value) for value in re.findall(r"\d+", pair_match.group(1))]
if len(pair_masks) != 23:
    raise SystemExit(f"unexpected f3PairMask length: {len(pair_masks)}")

table_match = re.search(r"def f3Table\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
if table_match is None:
    raise SystemExit("could not locate f3Table")
table = [
    [int(value) for value in re.findall(r"\d+", row)]
    for row in re.findall(r"#\[([^\]]*)\]", table_match.group(1))
]
if len(table) != 23 or any(len(row) != 23 for row in table):
    raise SystemExit("unexpected f3Table shape")

core_mask = literal_mask("f3Core")
core = {state for state in range(23) if (core_mask >> state) & 1}
if core != {16, 19, 20}:
    raise SystemExit(f"unexpected f3Core states: {sorted(core)}")

pure = {0}
frontier = [0]
while frontier:
    left = frontier.pop()
    for right in tuple(pure):
        for state in (table[left][right], table[right][left]):
            if state not in pure:
                pure.add(state)
                frontier.append(state)
if pure != {0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12}:
    raise SystemExit(f"unexpected pure F3 states: {sorted(pure)}")

context_states = {3, 16, 20}
transitions = {}
for context_state in sorted(context_states):
    left_outputs = {table[context_state][p] for p in pure}
    right_outputs = {table[p][context_state] for p in pure}
    if not left_outputs <= context_states or not right_outputs <= context_states:
        raise SystemExit("pure-context transition escaped the context-state set")
    transitions[context_state] = (left_outputs, right_outputs)

entry_sibling_states = {
    (16, "left"): sorted(p for p in pure if table[16][p] == 3),
    (16, "right"): sorted(p for p in pure if table[p][16] == 3),
    (20, "left"): sorted(p for p in pure if table[20][p] == 3),
    (20, "right"): sorted(p for p in pure if table[p][20] == 3),
}
expected_entries = {
    (16, "left"): sorted(pure),
    (16, "right"): [3, 5, 7, 10, 11],
    (20, "left"): [3],
    (20, "right"): [3, 5, 7, 10, 11],
}
if entry_sibling_states != expected_entries:
    raise SystemExit(f"unexpected F3 state-3 entry boundary: {entry_sibling_states}")
if transitions[3] != ({3}, {3}):
    raise SystemExit(f"state 3 is not absorbing under pure-context extensions: {transitions[3]}")

reachable = {3}
frontier = [3]
while frontier:
    state = frontier.pop()
    for target in range(23):
        if (pair_masks[state] >> target) & 1 and target not in reachable:
            reachable.add(target)
            frontier.append(target)

expected = {3, 7, 8, 16, 17, 18, 19, 20, 21, 22}
if reachable != expected:
    raise SystemExit(f"unexpected F3 relation closure: {sorted(reachable)}")

print(f"f3_relation_closure_from_3={sorted(reachable)}")
print(f"f3_core_intersection={sorted(reachable & core)}")
print(f"f3_relation_states_outside_core={sorted(reachable - core)}")
print(f"f3_pure_states={sorted(pure)}")
print(f"f3_context_transition_outputs={transitions}")
print(f"f3_state3_entry_sibling_states={entry_sibling_states}")
print("f3_relation_closure_audit=passed")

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

core_mask = literal_mask("f3Core")
core = {state for state in range(23) if (core_mask >> state) & 1}
if core != {16, 19, 20}:
    raise SystemExit(f"unexpected f3Core states: {sorted(core)}")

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
print("f3_relation_closure_audit=passed")

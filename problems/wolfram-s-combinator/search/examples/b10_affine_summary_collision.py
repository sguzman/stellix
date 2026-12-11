#!/usr/bin/env python3
"""Exact small counterexample to transition closure of the N-R050 summary."""

from functools import lru_cache
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[4]
FOUNDATION = ROOT / "problems/wolfram-s-combinator/Foundation.lean"
S = "S"


def read_g_table():
    source = FOUNDATION.read_text()
    body = source.split("def gTable", 1)[1].split("def gOp", 1)[0]
    rows = []
    for line in body.splitlines():
        stripped = line.strip()
        if stripped.startswith("#["):
            row = [int(n) for n in re.findall(r"\d+", stripped)]
            if row:
                rows.append(row)
    if len(rows) != 26 or any(len(row) != 26 for row in rows):
        raise SystemExit("could not parse the pinned 26x26 G table")
    return rows


def app(left, right):
    return (left, right)


def spine(term):
    args = []
    while isinstance(term, tuple):
        args.append(term[1])
        term = term[0]
    return term, list(reversed(args))


def main():
    g_table = read_g_table()

    @lru_cache(None)
    def g_state(term):
        if term == S:
            return 0
        return g_table[g_state(term[0])][g_state(term[1])]

    @lru_cache(None)
    def q_state(term):
        head, args = spine(term)
        return (g_state(term), 0, min(3, len(args)),
                tuple(g_state(arg) for arg in args[-2:]))

    def is_root_redex(term):
        head, args = spine(term)
        return head == S and len(args) == 3

    def redexes(term, address=()):
        found = [address] if is_root_redex(term) else []
        if isinstance(term, tuple):
            found.extend(redexes(term[0], address + ("L",)))
            found.extend(redexes(term[1], address + ("R",)))
        return found

    def at(term, address):
        for side in address:
            term = term[0] if side == "L" else term[1]
        return term

    def profile(redex):
        _, args = spine(redex)
        return tuple(g_state(arg) for arg in args)

    def summary(term):
        events = frozenset((profile(at(term, address)), "identity-affine")
                           for address in redexes(term))
        return q_state(term), events

    # Both are normal S-only trees with G state 16, but distinct Q tails.
    a = app(S, app(S, app(app(S, S), S)))
    b = app(S, app(app(S, app(S, S)), S))
    if redexes(a) or redexes(b):
        raise SystemExit("chosen payloads must be normal")
    if (g_state(a), g_state(b)) != (16, 16):
        raise SystemExit("payload G states changed")
    if q_state(a) != (16, 0, 1, (7,)) or q_state(b) != (16, 0, 1, (10,)):
        raise SystemExit("payload collision changed")

    def source(payload):
        return app(app(app(S, payload), S), S)

    left_source, right_source = source(a), source(b)
    expected_source_events = frozenset({((16, 0, 0), "identity-affine")})
    if redexes(left_source) != [()]:
        raise SystemExit("left source is not a single root redex")
    if redexes(right_source) != [()]:
        raise SystemExit("right source is not a single root redex")
    if summary(left_source) != summary(right_source):
        raise SystemExit("source affine summaries should coincide")
    if summary(left_source)[1] != expected_source_events:
        raise SystemExit("unexpected source event profile")
    if summary(left_source)[0] != (14, 0, 3, (0, 0)):
        raise SystemExit("unexpected shared source Q state")

    def contract_root(term):
        _, args = spine(term)
        x, y, z = args
        return app(app(x, z), app(y, z))

    left_target = contract_root(left_source)
    right_target = contract_root(right_source)
    if left_target != app(app(a, S), app(S, S)):
        raise SystemExit("left contractum does not match the native S rule")
    if right_target != app(app(b, S), app(S, S)):
        raise SystemExit("right contractum does not match the native S rule")
    if redexes(left_target) != [()] or redexes(right_target) != [()]:
        raise SystemExit("each reduct must have exactly one root redex")
    if summary(left_target)[0] != summary(right_target)[0]:
        raise SystemExit("successor root states should still coincide")
    if summary(left_target)[0] != (14, 0, 3, (0, 2)):
        raise SystemExit("unexpected shared successor Q state")
    if summary(left_target)[1] == summary(right_target)[1]:
        raise SystemExit("successor event profiles should differ")
    expected_next = (
        frozenset({((7, 0, 2), "identity-affine")}),
        frozenset({((10, 0, 2), "identity-affine")}),
    )
    if (summary(left_target)[1], summary(right_target)[1]) != expected_next:
        raise SystemExit("unexpected successor event profiles")

    print(f"payload_G_states={(g_state(a), g_state(b))}")
    print(f"payload_Q_states={(q_state(a), q_state(b))}")
    print(f"shared_source_summary={summary(left_source)}")
    print(f"successor_Q_states_equal={summary(left_target)[0] == summary(right_target)[0]}")
    print(f"successor_events={(summary(left_target)[1], summary(right_target)[1])}")
    print("affine_summary_transition_collision=passed")


if __name__ == "__main__":
    main()

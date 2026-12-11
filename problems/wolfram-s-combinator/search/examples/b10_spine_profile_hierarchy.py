#!/usr/bin/env python3
"""Bounded corroboration for the fixed-depth spine-profile obstruction."""

from functools import lru_cache
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[4]
FOUNDATION = ROOT / "problems/wolfram-s-combinator/Foundation.lean"
S, H = "S", "h"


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
        if term in (S, H):
            return 0 if term == S else 1
        return g_table[g_state(term[0])][g_state(term[1])]

    @lru_cache(None)
    def sigma(term, depth):
        """Q_0 plus recursively annotated last two spine arguments."""
        if term in (S, H):
            base = (g_state(term), 0 if term == S else 1, 0, ())
        else:
            head, args = spine(term)
            base = (g_state(term), 0 if head == S else 1,
                    min(3, len(args)),
                    tuple(g_state(arg) for arg in args[-2:]))
        if depth == 0:
            return base
        _, args = spine(term)
        return (sigma(term, depth - 1),
                tuple(sigma(arg, depth - 1) for arg in args[-2:]))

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

    def wrap(term):
        return app(app(S, term), S)

    def iterate(term, count):
        for _ in range(count):
            term = wrap(term)
        return term

    def contract_root(term):
        _, args = spine(term)
        x, y, z = args
        return app(app(x, z), app(y, z))

    def event_profile(term, address, depth):
        _, args = spine(at(term, address))
        return tuple(sigma(arg, depth) for arg in args)

    a = app(S, app(S, app(app(S, S), S)))
    b = app(S, app(app(S, app(S, S)), S))
    if (g_state(a), g_state(b)) != (16, 16):
        raise SystemExit("base payload G states changed")
    if sigma(a, 0) == sigma(b, 0):
        raise SystemExit("base Q_0 states should differ")
    if redexes(a) or redexes(b):
        raise SystemExit("base payloads must be normal")

    checked = 0
    for depth in range(9):
        # W^depth(a), W^depth(b) still differ at depth exactly `depth`.
        left_hidden = iterate(a, depth)
        right_hidden = iterate(b, depth)
        if sigma(left_hidden, depth) == sigma(right_hidden, depth):
            raise SystemExit(f"expected Q_{depth} to distinguish hidden payloads")

        # One more wrapper pushes this distinction beyond Q_depth.
        u, v = wrap(left_hidden), wrap(right_hidden)
        if sigma(u, depth) != sigma(v, depth):
            raise SystemExit(f"Q_{depth} failed to collapse one wrapper at depth {depth}")
        if redexes(u) or redexes(v):
            raise SystemExit("wrapped arguments must remain normal")

        left_core = app(app(app(S, u), S), S)
        right_core = app(app(app(S, v), S), S)
        left_source, right_source = app(H, left_core), app(H, right_core)
        if redexes(left_source) != [("R",)] or redexes(right_source) != [("R",)]:
            raise SystemExit("each source must have exactly one LO redex")
        if sigma(left_source, depth) != sigma(right_source, depth):
            raise SystemExit(f"source Q_{depth} states should coincide")
        if event_profile(left_source, ("R",), depth) != event_profile(
                right_source, ("R",), depth):
            raise SystemExit(f"source Q_{depth} event profiles should coincide")

        left_target = app(H, contract_root(left_core))
        right_target = app(H, contract_root(right_core))
        if redexes(left_target) != [("R", "L")]:
            raise SystemExit("left reduct should expose exactly one LO redex")
        if redexes(right_target) != [("R", "L")]:
            raise SystemExit("right reduct should expose exactly one LO redex")
        left_next = event_profile(left_target, ("R", "L"), depth)
        right_next = event_profile(right_target, ("R", "L"), depth)
        if left_next == right_next:
            raise SystemExit(f"successor Q_{depth} profiles should differ")

        # Both source contexts are h[□]; both successor contexts are
        # h(□ (S S)). Thus their affine context actions match syntactically.
        checked += 1

    print(f"fixed_depths_checked={checked}")
    print(f"base_G_states={(g_state(a), g_state(b))}")
    print(f"base_Q0_states={(sigma(a, 0), sigma(b, 0))}")
    print("source_profiles_equal_and_successors_differ_at_each_depth=True")
    print("spine_profile_hierarchy_check=passed")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Counterexample to Q-triple events plus affine context actions."""

from functools import lru_cache
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[4]
FOUNDATION = ROOT / "problems/wolfram-s-combinator/Foundation.lean"
S = "S"
H = "h"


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
    def q_state(term):
        if term in (S, H):
            return (g_state(term), 0 if term == S else 1, 0, ())
        head, args = spine(term)
        return (g_state(term), 0 if head == S else 1, min(3, len(args)),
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

    def q_profile(redex):
        _, args = spine(redex)
        return tuple(q_state(arg) for arg in args)

    def contract_root(term):
        _, args = spine(term)
        x, y, z = args
        return app(app(x, z), app(y, z))

    # Reuse the normal, equal-G payloads from N-R052. Their Q states differ.
    a = app(S, app(S, app(app(S, S), S)))
    b = app(S, app(app(S, app(S, S)), S))
    if g_state(a) != 16 or g_state(b) != 16:
        raise SystemExit("payload G states changed")
    if q_state(a) != (16, 0, 1, (7,)) or q_state(b) != (16, 0, 1, (10,)):
        raise SystemExit("payload Q states changed")
    if redexes(a) or redexes(b):
        raise SystemExit("payloads must be normal")

    # u=S a S and v=S b S are normal and have the same Q state. Appending S
    # exposes a redex whose first argument is respectively a or b.
    u, v = app(app(S, a), S), app(app(S, b), S)
    if q_state(u) != q_state(v):
        raise SystemExit("embedded arguments must have the same Q state")
    if redexes(u) or redexes(v):
        raise SystemExit("embedded arguments must be normal")

    def source(argument):
        return app(H, app(app(app(S, argument), S), S))

    left_source, right_source = source(u), source(v)
    if redexes(left_source) != [("R",)] or redexes(right_source) != [("R",)]:
        raise SystemExit("sources must have one redex below the inert hole")
    if q_state(left_source) != q_state(right_source):
        raise SystemExit("source Q states should coincide")
    if q_profile(at(left_source, ("R",))) != q_profile(at(right_source, ("R",))):
        raise SystemExit("source Q-triple event profiles should coincide")
    if q_profile(at(left_source, ("R",))) != (q_state(u), q_state(S), q_state(S)):
        raise SystemExit("unexpected source Q-triple profile")
    # The source event context is h[□] for both, with no boundary events.

    left_target = app(H, contract_root(at(left_source, ("R",))))
    right_target = app(H, contract_root(at(right_source, ("R",))))
    if left_target != app(H, app(app(u, S), app(S, S))):
        raise SystemExit("left contractum differs from the native rule")
    if right_target != app(H, app(app(v, S), app(S, S))):
        raise SystemExit("right contractum differs from the native rule")
    if redexes(left_target) != [("R", "L")] or redexes(right_target) != [("R", "L")]:
        raise SystemExit("each reduct must have one left-child redex")
    left_event = at(left_target, ("R", "L"))
    right_event = at(right_target, ("R", "L"))
    if q_profile(left_event) != (q_state(a), q_state(S), q_state(S)):
        raise SystemExit("unexpected left successor event profile")
    if q_profile(right_event) != (q_state(b), q_state(S), q_state(S)):
        raise SystemExit("unexpected right successor event profile")
    if q_profile(left_event) == q_profile(right_event):
        raise SystemExit("successor Q-triple profiles should differ")
    # The event contexts are the same frame h (□ (S S)) in both.

    print(f"hidden_payload_Q_states={(q_state(a), q_state(b))}")
    print(f"shared_argument_Q_state={q_state(u)}")
    print(f"shared_source_Q_state={q_state(left_source)}")
    print(f"shared_source_Q_profile={q_profile(left_source)}")
    print(f"successor_Q_profiles={(q_profile(left_event), q_profile(right_event))}")
    print("qprofile_affine_transition_collision=passed")


if __name__ == "__main__":
    main()

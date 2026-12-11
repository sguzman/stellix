#!/usr/bin/env python3
"""Exact low-cost check of the N-R048 boundary-event transformer.

Enumerates the two-tail root interface, checks the N-R043 equality of the
root-state maps for S(h x) and S(h(x S)) on every abstract input, and counts
the inputs where the second context adds its one boundary redex event.
"""

from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[4]
FOUNDATION = ROOT / "problems/wolfram-s-combinator/Foundation.lean"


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


def append_spine(spine, right_g):
    arity, tail = spine
    if arity == 0:
        return (1, (right_g,))
    if arity == 1:
        return (2, (tail[0], right_g))
    if arity == 2:
        return (3, (tail[1], right_g))
    return (3, (tail[1], right_g))


def main():
    g_table = read_g_table()

    # Root state: (G state, head kind: S=0/other=1, (arity cap 3, last args)).
    spines = [(0, ())]
    spines += [(1, (a,)) for a in range(26)]
    spines += [(2, (a, b)) for a in range(26) for b in range(26)]
    spines += [(3, (a, b)) for a in range(26) for b in range(26)]
    states = [(g, head, spine)
              for g in range(26) for head in range(2) for spine in spines]

    def app(left, right):
        return (g_table[left[0]][right[0]], left[1],
                append_spine(left[2], right[0]))

    s_state = (0, 0, (0, ()))
    h_state = (1, 1, (0, ()))

    def c0(state):
        return app(s_state, app(h_state, state))

    def c1(state):
        return app(s_state, app(h_state, app(state, s_state)))

    if len(states) != 71_708:
        raise SystemExit("root interface cardinality mismatch")

    c0_map = tuple(c0(state) for state in states)
    c1_map = tuple(c1(state) for state in states)
    if c0_map != c1_map:
        raise SystemExit("N-R043 root context maps are no longer equal")

    # The extra x S frame contributes exactly its saturated-root event.
    guarded = [state for state in states
               if state[1] == 0 and state[2][0] == 2]
    if len(guarded) != 26 * 26 * 26:
        raise SystemExit("boundary-event guard count mismatch")

    def root_profile(left, right):
        arity, tail = left[2]
        if left[1] == 0 and arity == 2:
            return (tail[0], tail[1], right[0])
        return None

    for state in guarded:
        if root_profile(state, s_state) != (state[2][1][0],
                                             state[2][1][1], 0):
            raise SystemExit("boundary event profile mismatch")
    for state in states:
        expected = state[1] == 0 and state[2][0] == 2
        if (root_profile(state, s_state) is not None) != expected:
            raise SystemExit("boundary event presence mismatch")

    p = app(app(s_state, s_state), s_state)
    if p[1] != 0 or p[2][0] != 2 or root_profile(p, s_state) != (0, 0, 0):
        raise SystemExit("P = ((S S) S) no longer witnesses boundary event")

    print(f"root_interface_states={len(states)}")
    print(f"root_context_map_inputs_checked={len(states)}")
    print("root_context_maps_equal=True")
    print(f"boundary_event_states={len(guarded)}")
    print("boundary_event_profile_matches_all_states=True")
    print("P_probe_profile=(0,0,0)")
    print("residual_event_transformer_check=passed")


if __name__ == "__main__":
    main()

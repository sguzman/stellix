#!/usr/bin/env python3
"""Boundedly check the finite tree-automaton separator from N-R057."""

from collections import defaultdict


S = "S"


def hole(index):
    return ("hole", index)


def is_hole(term):
    return isinstance(term, tuple) and len(term) == 2 and term[0] == "hole"


def app(left, right):
    return (left, right)


def wrap(term):
    return app(app(S, term), S)


def apply_args(head, args):
    for arg in args:
        head = app(head, arg)
    return head


def compile_singleton(term, prefix, root_state, transitions, states, path=""):
    """Compile one ground tree pattern into a bottom-up NTA branch."""
    if term == S:
        states.add(S)
        return S
    left_state = compile_singleton(
        term[0], prefix, root_state, transitions, states, path + "L"
    )
    right_state = compile_singleton(
        term[1], prefix, root_state, transitions, states, path + "R"
    )
    result = root_state if path == "" else f"{prefix}_{path}"
    states.add(result)
    transitions[(left_state, right_state)].add(result)
    return result


def main():
    # These are the N-R052 payloads, as application trees.
    a = app(S, app(S, app(app(S, S), S)))
    b = app(S, app(app(S, app(S, S)), S))

    transitions = defaultdict(set)
    states = set()
    compile_singleton(a, "Apat", "A", transitions, states)
    compile_singleton(b, "Bpat", "B", transitions, states)

    # Grammar A ::= a | W(A), B ::= b | W(B), with W(t)=((S t) S).
    states.update({"WA", "WB"})
    transitions[(S, "A")].add("WA")
    transitions[("WA", S)].add("A")
    transitions[(S, "B")].add("WB")
    transitions[("WB", S)].add("B")

    def deterministic_app(left_set, right_set):
        result = set()
        for left in left_set:
            for right in right_set:
                result.update(transitions.get((left, right), ()))
        return frozenset(result)

    state_s = frozenset({S})

    def evaluate(term):
        if term == S:
            return state_s
        if is_hole(term):
            return frozenset()
        return deterministic_app(evaluate(term[0]), evaluate(term[1]))

    def deterministic_wrap(state):
        return deterministic_app(
            deterministic_app(state_s, state), state_s
        )

    state_a = evaluate(a)
    state_b = evaluate(b)
    seen_a, seen_b = set(), set()
    for depth in range(129):
        assert "A" in state_a and "B" not in state_a, ("A-family", depth)
        assert "B" in state_b and "A" not in state_b, ("B-family", depth)
        assert state_a != state_b, ("state collision", depth)
        seen_a.add(state_a)
        seen_b.add(state_b)
        state_a = deterministic_wrap(state_a)
        state_b = deterministic_wrap(state_b)

    # The automaton has no state transition for root spines with >=3 args:
    # every singleton pattern and both W wrapper transitions have smaller
    # root spine arity. Check representative overapplied roots as corroboration.
    samples = (S, a, b, wrap(a), hole(0), hole(1))
    overapplied_checked = 0
    for arity in range(3, 9):
        for offset in range(len(samples)):
            args = [samples[(offset + index) % len(samples)] for index in range(arity)]
            assert evaluate(apply_args(S, args)) == frozenset(), arity
            overapplied_checked += 1

    print(f"nondeterministic_states={len(states)}")
    print(f"determinized_states_seen_a={len(seen_a)}")
    print(f"determinized_states_seen_b={len(seen_b)}")
    print(f"family_a_state={sorted(next(iter(seen_a)))}")
    print(f"family_b_state={sorted(next(iter(seen_b)))}")
    print("separated_depths_checked=0..128")
    print(f"overapplied_root_samples_empty={overapplied_checked}")
    print("PASS: the finite tree automaton separates both wrapper families")


if __name__ == "__main__":
    main()

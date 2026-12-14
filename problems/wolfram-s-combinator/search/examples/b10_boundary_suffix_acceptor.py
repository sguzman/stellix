"""Exact table audit of state-(3,3) one-hole root-event profiles.

The script computes reachable joint (F3,G) state sets for closed,
exactly-one-hole, and nonempty-hole trees. It finds the shortest exactly-one-
hole source for ``S a b S -> (a S) (b S)``, then enumerates all possible root
redexes ``S a b c -> (a c) (b c)`` in the positive-hole grammar whose source
state is (3,3) and whose contractum G-state is accepted. It compares those
local profiles with the bounded seed frontier.
Run under the negative-lane cap:

    ulimit -v 131072; ulimit -t 5
    python3 problems/wolfram-s-combinator/search/examples/b10_boundary_suffix_acceptor.py

This is finite table corroboration, not a Lean theorem or a result about
reachability from ``f3Seed S``.
"""

from pathlib import Path
import re


FOUNDATION = Path(__file__).resolve().parents[2] / "Foundation.lean"
SOURCE = FOUNDATION.read_text()


def read_table(name: str, size: int) -> list[list[int]]:
    match = re.search(
        "def " + name + r"\b.*?:=\s*#\[(.*?)\n\]", SOURCE, re.S
    )
    if match is None:
        raise SystemExit(f"could not locate checked-in {name}")
    rows = [
        [int(value) for value in re.findall(r"\d+", row)]
        for row in re.findall(r"#\[([^\]]*)\]", match.group(1))
    ]
    if len(rows) != size or any(len(row) != size for row in rows):
        raise SystemExit(f"unexpected {name} dimensions")
    return rows


F3 = read_table("f3Table", 23)
G = read_table("gTable", 26)
accept_match = re.search(
    r"^abbrev gAccept\b.*?\((\d+)\s*:\s*Nat\)\.testBit", SOURCE, re.M
)
if accept_match is None or int(accept_match.group(1)) != 67108855:
    raise SystemExit("gAccept mask differs from the audited literal")
G_ACCEPT_MASK = int(accept_match.group(1))
# Exact output sets from f3_context_closure.py at the 128 MiB / 5 second cap.
# The BFS set covers complete layers 0--10 plus 108 discovered layer-11
# terms; the next sets cover the full streamed distance-11 and distance-12
# source families (11,370 terms at d=12 with path multiplicity).  The d=12
# set is recorded in N-R016.
F3_SEED_BFS_CAPPED_PROFILES = {
    (0, 0, 51), (0, 0, 56), (0, 0, 59), (0, 50, 51), (2, 0, 50),
    (5, 0, 51), (5, 0, 56), (5, 0, 59), (24, 4, 51), (24, 4, 56),
    (24, 4, 59), (50, 0, 56), (50, 54, 59), (51, 54, 54),
    (51, 56, 0), (56, 57, 57),
}
F3_SEED_DISTANCE11_PROFILES = {
    (0, 0, 1), (0, 0, 3), (0, 0, 4), (1, 0, 3), (1, 4, 1),
    (1, 4, 4), (3, 3, 3), (4, 3, 0), (4, 4, 4), (5, 0, 1),
    (5, 0, 3), (5, 0, 4), (15, 4, 1), (15, 4, 3), (15, 4, 4),
}
F3_SEED_DISTANCE12_PROFILES = {
    (0, 0, 1), (0, 0, 3), (0, 0, 4), (1, 0, 3), (1, 4, 1),
    (1, 4, 4), (3, 3, 3), (4, 3, 0), (4, 4, 4), (5, 0, 1),
    (5, 0, 3), (5, 0, 4), (15, 4, 1), (15, 4, 3), (15, 4, 4),
}
F3_SEED_CHECKED_PROFILES = (
    F3_SEED_BFS_CAPPED_PROFILES
    | F3_SEED_DISTANCE11_PROFILES
    | F3_SEED_DISTANCE12_PROFILES
)
S = "S"
HOLE = "h"
State = tuple[int, int]
Term = str | tuple["Term", "Term"]


def app_state(left: State, right: State) -> State:
    return F3[left[0]][right[0]], G[left[1]][right[1]]


def size(term: Term) -> int:
    if isinstance(term, str):
        return 1
    return size(term[0]) + size(term[1])


def leaf_copy_preimage_sites(term: Term, path: tuple[str, ...] = ()) -> list[tuple[str, ...]]:
    """Find subtrees of RHS shape ``(x S) (y S)`` for a size-preserving step."""
    if isinstance(term, str):
        return []
    sites = []
    left, right = term
    if (
        isinstance(left, tuple) and left[1] == S
        and isinstance(right, tuple) and right[1] == S
    ):
        sites.append(path)
    sites.extend(leaf_copy_preimage_sites(left, path + ("L",)))
    sites.extend(leaf_copy_preimage_sites(right, path + ("R",)))
    return sites


def leaf_copy_preimage_at(term: Term, path: tuple[str, ...]) -> Term:
    """Invert one contextual contraction whose third argument is literal S."""
    if not path:
        left, right = term
        if not (
            isinstance(left, tuple) and left[1] == S
            and isinstance(right, tuple) and right[1] == S
        ):
            raise ValueError("subtree is not of RHS form (x S) (y S)")
        return (((S, left[0]), right[0]), S)
    side, *rest = path
    if side == "L":
        return (leaf_copy_preimage_at(term[0], tuple(rest)), term[1])
    return (term[0], leaf_copy_preimage_at(term[1], tuple(rest)))


def leaf_copy_step_at(term: Term, path: tuple[str, ...]) -> Term:
    """Apply the native redex with third argument S at the selected site."""
    if not path:
        if not (
            isinstance(term, tuple) and isinstance(term[0], tuple)
            and isinstance(term[0][0], tuple) and term[0][0][0] == S
            and term[1] == S
        ):
            raise ValueError("subtree is not a redex with third argument S")
        x, y = term[0][0][1], term[0][1]
        return ((x, S), (y, S))
    side, *rest = path
    if side == "L":
        return (leaf_copy_step_at(term[0], tuple(rest)), term[1])
    return (term[0], leaf_copy_step_at(term[1], tuple(rest)))


def holes(term: Term) -> int:
    if term == HOLE:
        return 1
    if isinstance(term, str):
        return 0
    return holes(term[0]) + holes(term[1])


def format_term(term: Term) -> str:
    if isinstance(term, str):
        return term
    return f"({format_term(term[0])} {format_term(term[1])})"


def offer(table: dict[State, Term], state: State, term: Term) -> bool:
    old = table.get(state)
    if old is None or size(term) < size(old):
        table[state] = term
        return True
    return False


# Each dictionary retains a minimum-leaf representative for its joint table
# state.  ``one_hole`` uses exactly one h: compositions combine it with a
# closed tree, never with another one-hole tree.
closed: dict[State, Term] = {(0, 0): S}
one_hole: dict[State, Term] = {(1, 1): HOLE}

while True:
    changed = False
    closed_items = list(closed.items())
    hole_items = list(one_hole.items())
    for left_state, left_term in closed_items:
        for right_state, right_term in closed_items:
            changed |= offer(
                closed,
                app_state(left_state, right_state),
                (left_term, right_term),
            )
        for right_state, right_term in hole_items:
            changed |= offer(
                one_hole,
                app_state(left_state, right_state),
                (left_term, right_term),
            )
    for left_state, left_term in hole_items:
        for right_state, right_term in closed_items:
            changed |= offer(
                one_hole,
                app_state(left_state, right_state),
                (left_term, right_term),
            )
    if not changed:
        break

# Reachable joint states for every finite term with one or more holes.  This
# wider grammar covers the descendants of a one-hole seed after copying:
# ``H+ ::= h | H+ C | C H+ | H+ H+``.
nonempty_hole_states: set[State] = {(1, 1)}
while True:
    next_states = (
        {app_state(left, right) for left in closed for right in nonempty_hole_states}
        | {app_state(left, right) for left in nonempty_hole_states for right in closed}
        | {
            app_state(left, right)
            for left in nonempty_hole_states
            for right in nonempty_hole_states
        }
    )
    updated_states = nonempty_hole_states | next_states
    if updated_states == nonempty_hole_states:
        break
    nonempty_hole_states = updated_states


def root_contraction(term: Term) -> Term | None:
    """Return the native S-root contractum, if term has shape S a b c."""
    if not isinstance(term, tuple) or not isinstance(term[0], tuple):
        return None
    left, c = term
    if not isinstance(left[0], tuple) or left[0][0] != S:
        return None
    x, y = left[0][1], left[1]
    return ((x, c), (y, c))


def boundary_source(a: Term, b: Term) -> Term:
    return (((S, a), b), S)


def boundary_target(a: Term, b: Term) -> Term:
    return ((a, S), (b, S))


def evaluate(term: Term) -> State:
    if term == S:
        return (0, 0)
    if term == HOLE:
        return (1, 1)
    return app_state(evaluate(term[0]), evaluate(term[1]))


candidates: list[tuple[int, Term, Term, Term, Term, State]] = []
for a_state, a_term in closed.items():
    for b_state, b_term in one_hole.items():
        source = boundary_source(a_term, b_term)
        target = boundary_target(a_term, b_term)
        target_state = evaluate(target)
        if evaluate(source) == (3, 3) and (G_ACCEPT_MASK >> target_state[1]) & 1:
            candidates.append(
                (size(source), a_term, b_term, source, target, target_state)
            )
for a_state, a_term in one_hole.items():
    for b_state, b_term in closed.items():
        source = boundary_source(a_term, b_term)
        target = boundary_target(a_term, b_term)
        target_state = evaluate(target)
        if evaluate(source) == (3, 3) and (G_ACCEPT_MASK >> target_state[1]) & 1:
            candidates.append(
                (size(source), a_term, b_term, source, target, target_state)
            )

if not candidates:
    raise SystemExit("no state-(3,3) accepted boundary witness found")

minimum = min(item[0] for item in candidates)
minima = [item for item in candidates if item[0] == minimum]
_, a, b, source, target, target_state = minima[0]
root_profile = (evaluate(a)[1], evaluate(b)[1], 0)
accepting_profiles = sorted(
    {(evaluate(item[1])[1], evaluate(item[2])[1], 0) for item in candidates}
)
frontier_profile_overlap = sorted(
    set(accepting_profiles) & F3_SEED_CHECKED_PROFILES
)
all_marked_states = set(closed) | nonempty_hole_states
all_marked_accepting_profiles: set[tuple[int, int, int]] = set()
all_marked_accepting_state_pairs = 0
for a_state in all_marked_states:
    for b_state in all_marked_states:
        if a_state not in nonempty_hole_states and b_state not in nonempty_hole_states:
            continue
        source_state = app_state(app_state(app_state((0, 0), a_state), b_state), (0, 0))
        profile_target_state = app_state(
            app_state(a_state, (0, 0)), app_state(b_state, (0, 0))
        )
        if source_state == (3, 3) and (G_ACCEPT_MASK >> profile_target_state[1]) & 1:
            all_marked_accepting_state_pairs += 1
            all_marked_accepting_profiles.add(
                (a_state[1], b_state[1], 0)
            )
all_marked_profile_overlap = sorted(
    all_marked_accepting_profiles & F3_SEED_CHECKED_PROFILES
)
# Broaden from the special trailing-S redex to every root redex S a b c.
# Each argument may be closed or contain holes, but at least one of the three
# arguments must contain a hole so the whole source lies in the descendant
# domain. The profile is (G(a), G(b), G(c)); this is exactly the local event
# triple already extracted for every frontier redex by f3_context_closure.py.
all_marked_root_redex_profiles: set[tuple[int, int, int]] = set()
all_marked_root_redex_state_triples = 0
for a_state in all_marked_states:
    for b_state in all_marked_states:
        for c_state in all_marked_states:
            if not (
                a_state in nonempty_hole_states
                or b_state in nonempty_hole_states
                or c_state in nonempty_hole_states
            ):
                continue
            source_state = app_state(
                app_state(app_state((0, 0), a_state), b_state), c_state
            )
            candidate_target_state = app_state(
                app_state(a_state, c_state), app_state(b_state, c_state)
            )
            if source_state == (3, 3) and (G_ACCEPT_MASK >> candidate_target_state[1]) & 1:
                all_marked_root_redex_state_triples += 1
                all_marked_root_redex_profiles.add(
                    (a_state[1], b_state[1], c_state[1])
                )
all_marked_root_redex_profile_overlap = sorted(
    all_marked_root_redex_profiles & F3_SEED_CHECKED_PROFILES
)
# Restrict to exactly one hole in the source and a closed third argument,
# which is exactly the case where the root contraction preserves one hole.
one_hole_root_event_triples_by_slot: dict[str, set[tuple[State, State, State]]] = {
    "a": set(),
    "b": set(),
}
one_hole_root_event_profiles_by_slot: dict[str, set[tuple[int, int, int]]] = {
    "a": set(),
    "b": set(),
}
one_hole_root_event_targets_by_slot: dict[str, set[State]] = {"a": set(), "b": set()}
for slot in ("a", "b"):
    for a_state in one_hole if slot == "a" else closed:
        for b_state in closed if slot == "a" else one_hole:
            for c_state in closed:
                one_hole_event_source_state = app_state(
                    app_state(app_state((0, 0), a_state), b_state), c_state
                )
                one_hole_event_target_state = app_state(
                    app_state(a_state, c_state), app_state(b_state, c_state)
                )
                if (
                    one_hole_event_source_state == (3, 3)
                    and (G_ACCEPT_MASK >> one_hole_event_target_state[1]) & 1
                ):
                    one_hole_root_event_triples_by_slot[slot].add(
                        (a_state, b_state, c_state)
                    )
                    one_hole_root_event_profiles_by_slot[slot].add(
                        (a_state[1], b_state[1], c_state[1])
                    )
                    one_hole_root_event_targets_by_slot[slot].add(
                        one_hole_event_target_state
                    )
# Retain a minimum-leaf concrete exactly-one-hole witness for the generalized
# root-event class. The table state test is sufficient for membership in that
# class, while the minimum representatives make the witness reproducible.
one_hole_root_candidates: list[tuple[int, Term, Term, Term, Term, tuple[int, int, int]]] = []

def record_one_hole_root_candidate(
    a_state: State, a_term: Term, b_state: State, b_term: Term,
    c_state: State, c_term: Term,
) -> None:
    source_state = app_state(app_state(app_state((0, 0), a_state), b_state), c_state)
    target_state = app_state(app_state(a_state, c_state), app_state(b_state, c_state))
    if source_state == (3, 3) and (G_ACCEPT_MASK >> target_state[1]) & 1:
        source = (((S, a_term), b_term), c_term)
        target = ((a_term, c_term), (b_term, c_term))
        profile = (a_state[1], b_state[1], c_state[1])
        one_hole_root_candidates.append(
            (size(source), a_term, b_term, c_term, target, profile)
        )

for a_state, a_term in one_hole.items():
    for b_state, b_term in closed.items():
        for c_state, c_term in closed.items():
            record_one_hole_root_candidate(
                a_state, a_term, b_state, b_term, c_state, c_term
            )
for a_state, a_term in closed.items():
    for b_state, b_term in one_hole.items():
        for c_state, c_term in closed.items():
            record_one_hole_root_candidate(
                a_state, a_term, b_state, b_term, c_state, c_term
            )
for a_state, a_term in closed.items():
    for b_state, b_term in closed.items():
        for c_state, c_term in one_hole.items():
            record_one_hole_root_candidate(
                a_state, a_term, b_state, b_term, c_state, c_term
            )
if not one_hole_root_candidates:
    raise SystemExit("no exactly-one-hole root-event witness found")
one_hole_root_minimum = min(item[0] for item in one_hole_root_candidates)
one_hole_root_minima = [
    item for item in one_hole_root_candidates if item[0] == one_hole_root_minimum
]
# Enumerate every syntax tree up to the candidate minimum, stratified by
# exact leaf count and hole count. This checks all syntactic minima, rather
# than only the minimum representative retained for each finite table state.
closed_terms_by_size: dict[int, set[Term]] = {1: {S}}
one_hole_terms_by_size: dict[int, set[Term]] = {1: {HOLE}}
for leaf_count in range(2, one_hole_root_minimum):
    closed_terms_by_size[leaf_count] = set()
    one_hole_terms_by_size[leaf_count] = set()
    for left_count in range(1, leaf_count):
        right_count = leaf_count - left_count
        closed_terms_by_size[leaf_count].update(
            (left, right)
            for left in closed_terms_by_size[left_count]
            for right in closed_terms_by_size[right_count]
        )
        one_hole_terms_by_size[leaf_count].update(
            (left, right)
            for left in one_hole_terms_by_size[left_count]
            for right in closed_terms_by_size[right_count]
        )
        one_hole_terms_by_size[leaf_count].update(
            (left, right)
            for left in closed_terms_by_size[left_count]
            for right in one_hole_terms_by_size[right_count]
        )
exact_root_candidates_by_argument_leaves: dict[int, list[tuple[Term, Term]]] = {}
for argument_leaves in range(3, one_hole_root_minimum):
    exact_candidates: list[tuple[Term, Term]] = []
    for a_leaves in range(1, argument_leaves - 1):
        for b_leaves in range(1, argument_leaves - a_leaves):
            c_leaves = argument_leaves - a_leaves - b_leaves
            term_families = (
                (one_hole_terms_by_size[a_leaves],
                 closed_terms_by_size[b_leaves],
                 closed_terms_by_size[c_leaves]),
                (closed_terms_by_size[a_leaves],
                 one_hole_terms_by_size[b_leaves],
                 closed_terms_by_size[c_leaves]),
                (closed_terms_by_size[a_leaves],
                 closed_terms_by_size[b_leaves],
                 one_hole_terms_by_size[c_leaves]),
            )
            for a_terms, b_terms, c_terms in term_families:
                for a_term in a_terms:
                    for b_term in b_terms:
                        for c_term in c_terms:
                            exact_source = (((S, a_term), b_term), c_term)
                            exact_target = ((a_term, c_term), (b_term, c_term))
                            if (
                                evaluate(exact_source) == (3, 3)
                                and (G_ACCEPT_MASK >> evaluate(exact_target)[1]) & 1
                            ):
                                assert holes(exact_source) == 1
                                exact_candidates.append((exact_source, exact_target))
    exact_root_candidates_by_argument_leaves[argument_leaves] = exact_candidates
exact_minimum_argument_leaves = min(
    n for n, candidates in exact_root_candidates_by_argument_leaves.items()
    if candidates
)
exact_minimum_root_candidates = exact_root_candidates_by_argument_leaves[
    exact_minimum_argument_leaves
]
_, one_hole_root_a, one_hole_root_b, one_hole_root_c, one_hole_root_target, one_hole_root_profile = one_hole_root_minima[0]
one_hole_root_source = (((S, one_hole_root_a), one_hole_root_b), one_hole_root_c)
one_hole_root_source_state = evaluate(one_hole_root_source)
one_hole_root_target_state = evaluate(one_hole_root_target)
f3_a = ((S, S), S)
f3_p = ((S, f3_a), S)
f3_d = ((S, f3_p), (S, HOLE))
f3_seed = (((S, (S, S)), S), f3_d)
f3_seed_right_s = (f3_seed, S)
assert holes(f3_seed_right_s) == 1
f3_seed_right_s_leaves = size(f3_seed_right_s)
one_hole_root_target_leaf_copy_preimages = leaf_copy_preimage_sites(
    one_hole_root_target
)
one_hole_root_target_predecessors = [
    (path, leaf_copy_preimage_at(one_hole_root_target, path))
    for path in one_hole_root_target_leaf_copy_preimages
]
leaf_preserving_reverse_trace = []
reverse_cursor = one_hole_root_target
for _ in range(32):
    sites = leaf_copy_preimage_sites(reverse_cursor)
    if len(sites) != 1:
        leaf_preserving_reverse_trace.append(("stop", len(sites)))
        break
    reverse_path = sites[0]
    reverse_cursor = leaf_copy_preimage_at(reverse_cursor, reverse_path)
    leaf_preserving_reverse_trace.append(
        (reverse_path, reverse_cursor, evaluate(reverse_cursor),
         holes(reverse_cursor), size(reverse_cursor),
         reverse_cursor == f3_seed_right_s)
    )
    if reverse_cursor == f3_seed_right_s:
        break
assert one_hole_root_target_leaf_copy_preimages == [("L",)]
assert len(one_hole_root_target_predecessors) == 1
target_leaf_preserving_predecessor = one_hole_root_target_predecessors[0][1]
assert target_leaf_preserving_predecessor != f3_seed_right_s
assert leaf_copy_preimage_sites(target_leaf_preserving_predecessor) == []
assert leaf_copy_step_at(
    target_leaf_preserving_predecessor, ("L",)
) == one_hole_root_target
assert leaf_preserving_reverse_trace[-1] == ("stop", 0)
assert len(closed) == 37
assert len(one_hole) == 21
assert set(one_hole) <= nonempty_hole_states
assert len(candidates) == 53
assert len(F3_SEED_BFS_CAPPED_PROFILES) == 16
assert len(F3_SEED_DISTANCE11_PROFILES) == 15
assert len(F3_SEED_DISTANCE12_PROFILES) == 15
assert not frontier_profile_overlap
assert all_marked_accepting_state_pairs == 64
assert len(all_marked_accepting_profiles) == 31
assert not all_marked_profile_overlap
assert all_marked_root_redex_state_triples == 4543
assert len(all_marked_root_redex_profiles) == 787
assert not all_marked_root_redex_profile_overlap
assert len(one_hole_root_event_triples_by_slot["a"]) == 1369
assert len(one_hole_root_event_profiles_by_slot["a"]) == 400
assert one_hole_root_event_targets_by_slot["a"] == {(3, 25)}
assert len(one_hole_root_event_triples_by_slot["b"]) == 1631
assert len(one_hole_root_event_profiles_by_slot["b"]) == 160
assert one_hole_root_event_targets_by_slot["b"] == {(3, 1), (3, 25)}
assert one_hole_root_source_state == (3, 3)
assert one_hole_root_target_state == (3, 25)
assert holes(one_hole_root_source) == holes(one_hole_root_target) == 1
assert (G_ACCEPT_MASK >> one_hole_root_target_state[1]) & 1
assert size(one_hole_root_source) == one_hole_root_minimum
assert one_hole_root_minimum == 11
assert len(one_hole_root_minima) == 3
assert len(one_hole_root_candidates) == 3432
assert exact_minimum_argument_leaves == one_hole_root_minimum - 1
assert all(
    not candidates
    for n, candidates in exact_root_candidates_by_argument_leaves.items()
    if n < exact_minimum_argument_leaves
)
assert len(exact_minimum_root_candidates) == 3
assert {source for source, _ in exact_minimum_root_candidates} == {
    (((S, item[1]), item[2]), item[3]) for item in one_hole_root_minima
}
assert {target for _, target in exact_minimum_root_candidates} == {
    item[4] for item in one_hole_root_minima
}
# Audit all three retained minimum representatives against the one-hole seed.
minimum_target_exclusion_audits = []
for candidate in one_hole_root_minima:
    candidate_target = candidate[4]
    candidate_holes = holes(candidate_target)
    candidate_sites = leaf_copy_preimage_sites(candidate_target)
    candidate_predecessors = [
        leaf_copy_preimage_at(candidate_target, path) for path in candidate_sites
    ]
    if candidate_holes > holes(f3_seed_right_s):
        assert candidate_holes == 2
        minimum_target_exclusion_audits.append(("hole-count", candidate_target))
    else:
        assert candidate_holes == holes(f3_seed_right_s) == 1
        assert size(candidate_target) == size(f3_seed_right_s) == 13
        assert len(candidate_sites) == 1
        predecessor = candidate_predecessors[0]
        assert predecessor != f3_seed_right_s
        assert leaf_copy_preimage_sites(predecessor) == []
        assert leaf_copy_step_at(predecessor, candidate_sites[0]) == candidate_target
        minimum_target_exclusion_audits.append(("inverse-terminal", candidate_target))
assert len(minimum_target_exclusion_audits) == 3
assert [kind for kind, _ in minimum_target_exclusion_audits].count("hole-count") == 2
assert [kind for kind, _ in minimum_target_exclusion_audits].count("inverse-terminal") == 1
# Saturate the paired F3/G action of every closed context on the two exact
# local event pairs. A context is generated by wrapping with closed trees on
# either side of the unique hole.
context_pair_starts = {
    ((3, 3), evaluate(target)),
    ((3, 3), one_hole_root_target_state),
}
context_pair_closure = set(context_pair_starts)
while True:
    next_pairs = {
        (app_state(closed_state, source_state),
         app_state(closed_state, target_state))
        for source_state, target_state in context_pair_closure
        for closed_state in closed
    } | {
        (app_state(source_state, closed_state),
         app_state(target_state, closed_state))
        for source_state, target_state in context_pair_closure
        for closed_state in closed
    }
    updated_pairs = context_pair_closure | next_pairs
    if updated_pairs == context_pair_closure:
        break
    context_pair_closure = updated_pairs
context_target_states_at_source_33 = {
    target_state
    for source_state, target_state in context_pair_closure
    if source_state == (3, 3)
}
assert context_pair_closure == {
    ((3, 3), (3, target_g)) for target_g in (1, 3, 4, 13, 18, 25)
}
assert context_target_states_at_source_33 == {
    (3, target_g) for target_g in (1, 3, 4, 13, 18, 25)
}
assert all(source_state == (3, 3) for source_state, _ in context_pair_closure)
# Exact state-pair closure for every one-hole-preserving symbolic contraction.
# R0 contains events in closed terms; R1 contains events in one-hole terms.
# If a step preserves one hole, its redex third argument is closed. The hole
# is therefore either in a/b at the root, or in the surrounding context.
event_pairs_zero = set()
for a_state in closed:
    for b_state in closed:
        for c_state in closed:
            event_pairs_zero.add((
                app_state(app_state(app_state((0, 0), a_state), b_state), c_state),
                app_state(app_state(a_state, c_state), app_state(b_state, c_state)),
            ))
event_pairs_one = set()
for a_state in one_hole:
    for b_state in closed:
        for c_state in closed:
            event_pairs_one.add((
                app_state(app_state(app_state((0, 0), a_state), b_state), c_state),
                app_state(app_state(a_state, c_state), app_state(b_state, c_state)),
            ))
for a_state in closed:
    for b_state in one_hole:
        for c_state in closed:
            event_pairs_one.add((
                app_state(app_state(app_state((0, 0), a_state), b_state), c_state),
                app_state(app_state(a_state, c_state), app_state(b_state, c_state)),
            ))

def wrap_event_pairs(
    pairs: set[tuple[State, State]], siblings: set[State]
) -> set[tuple[State, State]]:
    return {
        (app_state(sibling, source_state), app_state(sibling, target_state))
        for source_state, target_state in pairs
        for sibling in siblings
    } | {
        (app_state(source_state, sibling), app_state(target_state, sibling))
        for source_state, target_state in pairs
        for sibling in siblings
    }

while True:
    next_zero = event_pairs_zero | wrap_event_pairs(event_pairs_zero, set(closed))
    next_one = (
        event_pairs_one
        | wrap_event_pairs(event_pairs_one, set(closed))
        | wrap_event_pairs(event_pairs_zero, set(one_hole))
    )
    if next_zero == event_pairs_zero and next_one == event_pairs_one:
        break
    event_pairs_zero, event_pairs_one = next_zero, next_one
one_hole_event_targets_at_source_33 = {
    target_state for source_state, target_state in event_pairs_one
    if source_state == (3, 3)
}
one_hole_event_accepting_G_at_source_33 = {
    target_state[1] for target_state in one_hole_event_targets_at_source_33
    if (G_ACCEPT_MASK >> target_state[1]) & 1
}
one_hole_event_rejecting_G_at_source_33 = {
    target_state[1] for target_state in one_hole_event_targets_at_source_33
    if not ((G_ACCEPT_MASK >> target_state[1]) & 1)
}
assert len(event_pairs_zero) == 28
assert len(event_pairs_one) == 19
assert one_hole_event_targets_at_source_33 == {
    (3, 1), (3, 3), (3, 4), (3, 13), (3, 18), (3, 25),
    (16, 3), (19, 3), (20, 3),
}
assert one_hole_event_accepting_G_at_source_33 == {1, 4, 13, 18, 25}
assert one_hole_event_rejecting_G_at_source_33 == {3}
# Concrete context witnesses send each accepted local target to rejecting G3
# while preserving the source's joint state (3,3).
right_s_context_source = (source, S)
right_s_context_target = (target, S)
left_closed_context = ((S, (S, S)), S)
left_context_source = (left_closed_context, one_hole_root_source)
left_context_target = (left_closed_context, one_hole_root_target)
assert root_contraction(source) == target
assert evaluate(source) == (3, 3) and evaluate(target) == (3, 1)
assert root_contraction(one_hole_root_source) == one_hole_root_target
assert evaluate(right_s_context_source) == evaluate(right_s_context_target) == (3, 3)
assert holes(right_s_context_source) == holes(right_s_context_target) == 1
assert evaluate(one_hole_root_source) == (3, 3)
assert evaluate(one_hole_root_target) == (3, 25)
assert evaluate(left_closed_context) in closed
assert evaluate(left_context_source) == evaluate(left_context_target) == (3, 3)
assert holes(left_context_source) == holes(left_context_target) == 1
assert size(one_hole_root_target) == 13
assert f3_seed_right_s_leaves == 13
assert size(target_leaf_preserving_predecessor) == 13
assert holes(target_leaf_preserving_predecessor) == 1
assert evaluate(target_leaf_preserving_predecessor) == (3, 3)
assert minimum == 12
assert size(source) == size(target) == 12
assert holes(source) == holes(target) == 1
assert evaluate(source) == (3, 3)
assert target_state[1] == 1
assert (G_ACCEPT_MASK >> target_state[1]) & 1
assert root_profile == (0, 25, 0)

print(f"reachable_closed_joint_states={len(closed)}")
print(f"reachable_exact_one_hole_joint_states={len(one_hole)}")
print(f"state3_to_G_accepting_boundary_state_pairs={len(candidates)}")
print(f"state3_to_G_accepting_boundary_profiles={accepting_profiles}")
print(f"frontier_profile_overlap={frontier_profile_overlap}")
print(f"reachable_nonempty_hole_joint_states={len(nonempty_hole_states)}")
print(f"state3_to_G_accepting_boundary_pairs_any_hole_count={all_marked_accepting_state_pairs}")
print(f"state3_to_G_accepting_boundary_profiles_any_hole_count={len(all_marked_accepting_profiles)}")
print(f"frontier_profile_overlap_any_hole_count={all_marked_profile_overlap}")
print(f"state3_to_G_accepting_root_redex_state_triples_any_hole_count={all_marked_root_redex_state_triples}")
print(f"state3_to_G_accepting_root_redex_profiles_any_hole_count={len(all_marked_root_redex_profiles)}")
print("one_hole_root_event_triples_by_slot=", {k: len(v) for k, v in one_hole_root_event_triples_by_slot.items()})
print("one_hole_root_event_profiles_by_slot=", {k: len(v) for k, v in one_hole_root_event_profiles_by_slot.items()})
print(f"one_hole_root_event_targets_by_slot={one_hole_root_event_targets_by_slot}")
print(f"closed_context_pair_closure_size={len(context_pair_closure)}")
print(f"closed_context_target_states_at_source_33={sorted(context_target_states_at_source_33)}")
print(f"closed_context_rejecting_target_G_states={[q for q in sorted({t[1] for t in context_target_states_at_source_33}) if not (G_ACCEPT_MASK >> q) & 1]}")
print("one_hole_event_pair_state_counts=", {"zero": len(event_pairs_zero), "one": len(event_pairs_one)})
print(f"one_hole_event_targets_at_source_33={sorted(one_hole_event_targets_at_source_33)}")
print(f"one_hole_event_accepting_G_at_source_33={sorted(one_hole_event_accepting_G_at_source_33)}")
print(f"one_hole_event_rejecting_G_at_source_33={sorted(one_hole_event_rejecting_G_at_source_33)}")
print(f"root_redex_profile_overlap_with_seed_frontier={all_marked_root_redex_profile_overlap}")
print(f"one_hole_root_candidate_combinations={len(one_hole_root_candidates)}")
print(f"one_hole_root_minimum_leaves={one_hole_root_minimum}")
print(f"exact_syntax_minimum_root_sources={len(exact_minimum_root_candidates)}")
print(f"exact_syntax_minimum_source_leaves={exact_minimum_argument_leaves + 1}")
for exact_source, exact_target in sorted(
    exact_minimum_root_candidates, key=lambda pair: format_term(pair[0])
):
    print(
        f"exact_minimum_target={format_term(exact_target)} "
        f"holes={holes(exact_target)} leaves={size(exact_target)} "
        f"joint_state={evaluate(exact_target)}"
    )
print(f"one_hole_root_minimizers={len(one_hole_root_minima)}")
print(f"minimum_target_exclusion_kinds={[kind for kind, _ in minimum_target_exclusion_audits]}")
print(f"one_hole_root_profile={one_hole_root_profile}")
print(f"one_hole_root_source={format_term(one_hole_root_source)}")
print(f"one_hole_root_source_joint_state={one_hole_root_source_state}")
print(f"one_hole_root_target={format_term(one_hole_root_target)}")
print(f"one_hole_root_target_joint_state={one_hole_root_target_state}")
print(f"f3_seed_right_s_leaves={f3_seed_right_s_leaves}")
print(f"one_hole_root_target_leaf_copy_preimage_sites={one_hole_root_target_leaf_copy_preimages}")
print(f"one_hole_root_target_predecessors={[(path, format_term(term), evaluate(term), term == f3_seed_right_s) for path, term in one_hole_root_target_predecessors]}")
print(f"leaf_preserving_reverse_trace={[(item[0], format_term(item[1]) if len(item) > 1 and isinstance(item[1], tuple) else item[1], *item[2:]) for item in leaf_preserving_reverse_trace]}")
print(f"shortest_source_leaves={minimum}")
print(f"a={format_term(a)}")
print(f"b={format_term(b)}")
print(f"source={format_term(source)}")
print(f"source_joint_state={evaluate(source)}")
print(f"target={format_term(target)}")
print(f"target_joint_state={target_state}")
print(f"accepted_root_G_profile={root_profile}")
print(f"minimum_witnesses={len(minima)}")

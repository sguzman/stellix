"""Find small terms where the exact one-step G event signature loses updates."""

from functools import lru_cache
from pathlib import Path
import re

foundation = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = foundation.read_text()
table_match = re.search(r"def gTable\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
if table_match is None:
    raise SystemExit("could not locate gTable")
g = [[int(x) for x in re.findall(r"\d+", row)]
     for row in re.findall(r"#\[([^\]]*)\]", table_match.group(1))]
if len(g) != 26 or any(len(row) != 26 for row in g):
    raise SystemExit("unexpected gTable shape")
accept_match = re.search(r"^abbrev gAccept\b.*?\((\d+)\s*:\s*Nat\)\.testBit", source, re.M)
if accept_match is None:
    raise SystemExit("could not locate gAccept mask")
accept_mask = int(accept_match.group(1))

def app(a, b):
    return (a, b)

@lru_cache(None)
def state(t):
    if t in ("s", "h"):
        return 0 if t == "s" else 1
    return g[state(t[0])][state(t[1])]

@lru_cache(None)
def terms(n, holes):
    if n == 1:
        return ("h",) if holes == 1 else ("s",) if holes == 0 else ()
    return tuple(
        (a, b)
        for i in range(1, n)
        for left_holes in range(holes + 1)
        for a in terms(i, left_holes)
        for b in terms(n - i, holes - left_holes)
    )

@lru_cache(None)
def head(t):
    if t == "s":
        return (0,)
    if t == "h":
        return (3,)
    left, right = t
    h = head(left)
    r = state(right)
    if h[0] == 0:
        return (1, r)
    if h[0] == 1:
        return (2, h[1], r)
    return (3,)

@lru_cache(None)
def outcomes(t):
    """Set of (local G profile, whole-term target G) over all redexes."""
    if t in ("s", "h"):
        return frozenset()
    left, right = t
    ls, rs = state(left), state(right)
    lh = head(left)
    result = {
        (profile, g[target][rs])
        for profile, target in outcomes(left)
    }
    result.update(
        (profile, g[ls][target])
        for profile, target in outcomes(right)
    )
    if lh[0] == 2:
        x, y, z = lh[1], lh[2], rs
        local_target = g[g[x][z]][g[y][z]]
        result.add(((x, y, z), local_target))
    return frozenset(result)

def contract(t):
    if (isinstance(t, tuple) and isinstance(t[0], tuple)
            and isinstance(t[0][0], tuple) and t[0][0][0] == "s"):
        x, y, z = t[0][0][1], t[0][1], t[1]
        return ((x, z), (y, z))
    return None

def steps(t, address=()):
    result = []
    c = contract(t)
    if c is not None:
        result.append((c, address))
    if isinstance(t, tuple):
        result.extend((app(u, t[1]), path) for u, path in steps(t[0], address + ("L",)))
        result.extend((app(t[0], u), path) for u, path in steps(t[1], address + ("R",)))
    return result

def redex_addresses(t, address=()):
    result = [address] if contract(t) is not None else []
    if isinstance(t, tuple):
        result.extend(redex_addresses(t[0], address + ("L",)))
        result.extend(redex_addresses(t[1], address + ("R",)))
    return result

def at(t, address):
    for side in address:
        t = t[0] if side == "L" else t[1]
    return t

def replace_at(t, address, replacement):
    if not address:
        return replacement
    side, *rest = address
    if side == "L":
        return (replace_at(t[0], tuple(rest), replacement), t[1])
    return (t[0], replace_at(t[1], tuple(rest), replacement))

def context_target(t, address, local_state):
    node = t
    path = []
    for side in address:
        if side == "L":
            path.append((side, state(node[1])))
            node = node[0]
        else:
            path.append((side, state(node[0])))
            node = node[1]
    result = local_state
    for side, sibling in reversed(path):
        result = g[result][sibling] if side == "L" else g[sibling][result]
    return result

def explicit_outcomes(t):
    result = set()
    for address in redex_addresses(t):
        r = at(t, address)
        x, y, z = r[0][0][1], r[0][1], r[1]
        profile = (state(x), state(y), state(z))
        local = g[g[profile[0]][profile[2]]][g[profile[1]][profile[2]]]
        result.add((profile, context_target(t, address, local)))
    return frozenset(result)

def explicit_steps(t):
    return [(replace_at(t, address, contract(at(t, address))), address)
            for address in redex_addresses(t)]

def leaves(t):
    return 1 if t in ("s", "h") else leaves(t[0]) + leaves(t[1])

def holes(t):
    return int(t == "h") if t in ("s", "h") else holes(t[0]) + holes(t[1])

def signature(t):
    return (state(t), head(t), outcomes(t))

def compact(t):
    if t == "s":
        return "S"
    if t == "h":
        return "h"
    return f"({compact(t[0])} {compact(t[1])})"

def accepted(s):
    return (accept_mask >> s) & 1

def accepted_within_two_steps(t):
    for first, first_address in steps(t):
        if accepted(state(first)):
            return (1, first_address, first)
        for second, second_address in steps(first):
            if accepted(state(second)):
                return (2, first_address, second_address, second)
    return None

max_leaves = 10
terms_seen = 0
candidate_terms = 0
edges_seen = 0
representative = {}
transition_collision = None
two_step_acceptance_collision = None
collision_leaves = None
collision_hole_count = None
for n in range(1, max_leaves + 1):
    for hole_count in (0, 1):
        for t in terms(n, hole_count):
            terms_seen += 1
            source_events = outcomes(t)
            if state(t) != 3 or not source_events:
                continue
            candidate_terms += 1
            sig = signature(t)
            successors = steps(t)
            next_signatures = frozenset(signature(u) for u, _ in successors)
            edges_seen += len(next_signatures)
            accept_witness = accepted_within_two_steps(t)
            previous = representative.get(sig)
            if previous is None:
                representative[sig] = (t, next_signatures, accept_witness)
            else:
                if (bool(previous[2]) != bool(accept_witness)
                        and two_step_acceptance_collision is None):
                    two_step_acceptance_collision = (
                        previous[0], t, previous[1], next_signatures,
                        previous[2], accept_witness, sig
                    )
                    collision_leaves = n
                    collision_hole_count = hole_count
                if (previous[1] != next_signatures
                        and transition_collision is None):
                    transition_collision = (
                        previous[0], t, previous[1], next_signatures, sig
                    )
            if two_step_acceptance_collision is not None:
                break
        if two_step_acceptance_collision is not None:
            break
    if two_step_acceptance_collision is not None:
        break

print(f"max_leaves={max_leaves}")
print(f"search_stopped_at_first_acceptance_collision={two_step_acceptance_collision is not None}")
print(f"collision_leaf_count={collision_leaves}")
print(f"collision_hole_count={collision_hole_count}")
print(f"terms_seen={terms_seen}")
print(f"state3_with_redex_candidates={candidate_terms}")
print(f"distinct_signatures={len(representative)}")
print(f"deduplicated_successor_signatures_seen={edges_seen}")
print(f"transition_collision_found={transition_collision is not None}")
print(f"two_step_acceptance_collision_found={two_step_acceptance_collision is not None}")
collision = two_step_acceptance_collision or transition_collision
if collision is not None:
    if len(collision) == 7:
        left, right, left_next, right_next, left_accept, right_accept, sig = collision
    else:
        left, right, left_next, right_next, sig = collision
        left_accept = right_accept = None
    print(f"left_term={compact(left)}")
    print(f"right_term={compact(right)}")
    print(f"left_leaves={leaves(left)}")
    print(f"right_leaves={leaves(right)}")
    print(f"left_holes={holes(left)}")
    print(f"right_holes={holes(right)}")
    print(f"shared_signature={sig}")
    for label, term in (("left", left), ("right", right)):
        if outcomes(term) != explicit_outcomes(term):
            raise SystemExit(f"recursive/direct outcome mismatch for {label} source")
        if set(steps(term)) != set(explicit_steps(term)):
            raise SystemExit(f"recursive/direct step mismatch for {label} source")
        for successor, _ in steps(term):
            if outcomes(successor) != explicit_outcomes(successor):
                raise SystemExit(f"recursive/direct outcome mismatch after {label} step")
            if set(steps(successor)) != set(explicit_steps(successor)):
                raise SystemExit(f"recursive/direct step mismatch after {label} step")
    print("source_signatures_match_explicit_context_maps=True")
    print("source_steps_match_explicit_redex_addresses=True")
    print(f"left_accepted_path_within_two_steps={None if left_accept is None else (left_accept[0], left_accept[1:-1], compact(left_accept[-1]))}")
    print(f"right_accepted_path_within_two_steps={None if right_accept is None else (right_accept[0], right_accept[1:-1], compact(right_accept[-1]))}")
    left_first = steps(left)
    right_first = steps(right)
    print(f"left_first_successors={[(path, compact(term), state(term), signature(term), len(steps(term))) for term, path in left_first]}")
    print(f"right_first_successors={[(path, compact(term), state(term), signature(term), len(steps(term))) for term, path in right_first]}")
    print(f"right_accepted_target_g_state={None if right_accept is None else state(right_accept[-1])}")
    if left_accept is None:
        left_steps = steps(left)
        if (len(left_steps) != 1 or outcomes(left_steps[0][0])
                or explicit_outcomes(left_steps[0][0])):
            raise SystemExit("left negative witness is not a one-step normal form")
        if accepted(state(left)) or accepted(state(left_steps[0][0])):
            raise SystemExit("left source or its normal form is G-accepted")
        print("left_unique_successor_is_normal=True")
        print("left_source_and_normal_form_rejected=True")
    if right_accept is not None:
        if not accepted(state(right_accept[-1])):
            raise SystemExit("reported right descendant is not G-accepted")
        print("right_path_endpoint_is_G_accepted=True")
    print(f"left_successor_signatures={sorted(left_next, key=repr)}")
    print(f"right_successor_signatures={sorted(right_next, key=repr)}")
    print(f"left_successor_count={len(left_next)}")
    print(f"right_successor_count={len(right_next)}")
    print(f"shared_event_targets_rejected={all(not accepted(q) for _, q in sig[2])}")

"""Find small losses of information in exact one-step G event signatures."""

from functools import lru_cache
from pathlib import Path
import re

foundation = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = foundation.read_text()
f3_match = re.search(r"def f3Table\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
if f3_match is None:
    raise SystemExit("could not locate f3Table")
f3 = [[int(x) for x in re.findall(r"\d+", row)]
       for row in re.findall(r"#\[([^\]]*)\]", f3_match.group(1))]
if len(f3) != 23 or any(len(row) != 23 for row in f3):
    raise SystemExit("unexpected f3Table shape")
table_match = re.search(r"def gTable\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
if table_match is None:
    raise SystemExit("could not locate gTable")
g = [[int(x) for x in re.findall(r"\d+", row)]
     for row in re.findall(r"#\[([^\]]*)\]", table_match.group(1))]
if len(g) != 26 or any(len(row) != 26 for row in g):
    raise SystemExit("unexpected gTable shape")
exclusion_match = re.search(r"def exclusionTable\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
if exclusion_match is None:
    raise SystemExit("could not locate exclusionTable")
exclusion = [[int(x) for x in re.findall(r"\d+", row)]
             for row in re.findall(r"#\[([^\]]*)\]", exclusion_match.group(1))]
if len(exclusion) != 60 or any(len(row) != 60 for row in exclusion):
    raise SystemExit("unexpected exclusionTable shape")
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
def f3_state(t):
    if t in ("s", "h"):
        return 0 if t == "s" else 1
    return f3[f3_state(t[0])][f3_state(t[1])]

@lru_cache(None)
def exclusion_state(t):
    if t in ("s", "h"):
        return 0 if t == "s" else 1
    return exclusion[exclusion_state(t[0])][exclusion_state(t[1])]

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
    return context_map(t, address)[local_state]

def context_map(t, address):
    node = t
    path = []
    for side in address:
        if side == "L":
            path.append((side, state(node[1])))
            node = node[0]
        else:
            path.append((side, state(node[0])))
            node = node[1]
    mapping = tuple(range(26))
    for side, sibling in reversed(path):
        mapping = tuple(
            g[state_value][sibling] if side == "L"
            else g[sibling][state_value]
            for state_value in mapping
        )
    return mapping

def explicit_outcomes(t):
    result = set()
    for address in redex_addresses(t):
        r = at(t, address)
        x, y, z = r[0][0][1], r[0][1], r[1]
        profile = (state(x), state(y), state(z))
        local = g[g[profile[0]][profile[2]]][g[profile[1]][profile[2]]]
        result.add((profile, context_target(t, address, local)))
    return frozenset(result)

def redex_profile(t, address):
    r = at(t, address)
    x, y, z = r[0][0][1], r[0][1], r[1]
    return (state(x), state(y), state(z))

def full_context_events(t):
    return frozenset(
        (redex_profile(t, address), context_map(t, address))
        for address in redex_addresses(t)
    )

def addressed_full_signature(t):
    return (
        state(t), head(t),
        tuple((address, redex_profile(t, address), context_map(t, address))
              for address in redex_addresses(t)),
    )

def capped_left_spine(t):
    arity = 0
    while isinstance(t, tuple):
        arity = min(3, arity + 1)
        t = t[0]
    return (t, arity)

def left_spine_state_profile(t):
    args = []
    while isinstance(t, tuple):
        args.append(t[1])
        t = t[0]
    return (t, min(3, len(args)),
            tuple(state(arg) for arg in reversed(args[-3:])))

def spine_augmented_signature(t):
    events = []
    for address in redex_addresses(t):
        r = at(t, address)
        x, y, z = r[0][0][1], r[0][1], r[1]
        events.append((
            address,
            (state(x), state(y), state(z)),
            context_map(t, address),
            (capped_left_spine(x), capped_left_spine(y), capped_left_spine(z)),
        ))
    return (state(t), head(t), tuple(events))

def spine_state_signature(t):
    events = []
    for address in redex_addresses(t):
        r = at(t, address)
        x, y, z = r[0][0][1], r[0][1], r[1]
        events.append((
            address,
            (state(x), state(y), state(z)),
            context_map(t, address),
            (left_spine_state_profile(x), left_spine_state_profile(y),
             left_spine_state_profile(z)),
        ))
    return (state(t), head(t), tuple(events))

def nearest_frame_signature(t):
    events = []
    for address in redex_addresses(t):
        r = at(t, address)
        x, y, z = r[0][0][1], r[0][1], r[1]
        if address:
            parent = at(t, address[:-1])
            side = address[-1]
            sibling = parent[1] if side == "L" else parent[0]
            frame = (side, state(sibling))
        else:
            frame = None
        events.append((
            address,
            (state(x), state(y), state(z)),
            context_map(t, address),
            (left_spine_state_profile(x), left_spine_state_profile(y),
             left_spine_state_profile(z)),
            frame,
        ))
    return (state(t), head(t), tuple(events))

def bounded_frame_signature(t, frame_limit):
    events = []
    for address in redex_addresses(t):
        r = at(t, address)
        x, y, z = r[0][0][1], r[0][1], r[1]
        frames = []
        for distance in range(1, min(frame_limit, len(address)) + 1):
            parent = at(t, address[:-distance])
            side = address[-distance]
            sibling = parent[1] if side == "L" else parent[0]
            frames.append((side, state(sibling)))
        events.append((
            address,
            (state(x), state(y), state(z)),
            context_map(t, address),
            (left_spine_state_profile(x), left_spine_state_profile(y),
             left_spine_state_profile(z)),
            tuple(frames),
        ))
    return (state(t), head(t), tuple(events))

def root_spine_interface(t):
    """Finite root descriptor retaining marker-headed arity and last args."""
    args = []
    node = t
    while isinstance(node, tuple):
        args.append(state(node[1]))
        node = node[0]
    return (node, min(3, len(args)), tuple(reversed(args[-3:])))

def root_interface_signature(t):
    """Candidate compositional interface: root spine plus full-map events."""
    return (state(t), root_spine_interface(t), full_context_events(t))

def explicit_steps(t):
    return [(replace_at(t, address, contract(at(t, address))), address)
            for address in redex_addresses(t)]

def leaves(t):
    return 1 if t in ("s", "h") else leaves(t[0]) + leaves(t[1])

def holes(t):
    return int(t == "h") if t in ("s", "h") else holes(t[0]) + holes(t[1])

def signature(t):
    return (state(t), head(t), outcomes(t))

def full_signature(t):
    return (state(t), head(t), full_context_events(t))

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
    print(f"left_f3_state={f3_state(left)}")
    print(f"right_f3_state={f3_state(right)}")
    print(f"shared_f3_g_state={(f3_state(left), state(left))}")
    print(f"left_exclusion_state={exclusion_state(left)}")
    print(f"right_exclusion_state={exclusion_state(right)}")
    left_maps = [(address, context_map(left, address))
                 for address in redex_addresses(left)]
    right_maps = [(address, context_map(right, address))
                  for address in redex_addresses(right)]
    print(f"left_full_context_maps={left_maps}")
    print(f"right_full_context_maps={right_maps}")
    print(f"full_context_maps_equal={sorted(m for _, m in left_maps) == sorted(m for _, m in right_maps)}")
    profile = next(iter(sig[2]))[0]
    local_target = g[g[profile[0]][profile[2]]][g[profile[1]][profile[2]]]
    print(f"shared_local_target_g_state={local_target}")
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
    print(f"left_first_f3_states={[f3_state(term) for term, _ in left_first]}")
    print(f"right_first_f3_states={[f3_state(term) for term, _ in right_first]}")
    print(f"left_first_exclusion_states={[exclusion_state(term) for term, _ in left_first]}")
    print(f"right_first_exclusion_states={[exclusion_state(term) for term, _ in right_first]}")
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

# Probe whether retaining each entire unary context map repairs this collision
# on all pure and one-hole templates through nine leaves. This is still a
# bounded domain check, not a closure proof for Pre*(G).
full_max_leaves = 9
full_terms_seen = 0
full_state3_redex_terms = 0
full_representatives = {}
full_two_step_collision = None
full_transition_collision = None
for n in range(1, full_max_leaves + 1):
    for hole_count in (0, 1):
        for term in terms(n, hole_count):
            full_terms_seen += 1
            if state(term) != 3 or not outcomes(term):
                continue
            full_state3_redex_terms += 1
            sig_full = full_signature(term)
            witness = accepted_within_two_steps(term)
            previous = full_representatives.get(sig_full)
            if previous is None:
                full_representatives[sig_full] = (term, witness)
            else:
                if (full_two_step_collision is None
                        and bool(previous[1]) != bool(witness)):
                    full_two_step_collision = (
                        previous[0], term, previous[1], witness
                    )
                if full_transition_collision is None:
                    left_next = frozenset(
                        full_signature(successor)
                        for successor, _ in steps(previous[0])
                    )
                    right_next = frozenset(
                        full_signature(successor)
                        for successor, _ in steps(term)
                    )
                    if left_next != right_next:
                        full_transition_collision = (
                            previous[0], term, left_next, right_next
                        )
        if (full_two_step_collision is not None
                and full_transition_collision is not None):
            break
    if (full_two_step_collision is not None
            and full_transition_collision is not None):
        break
print(f"full_map_census_leaf_cap={full_max_leaves}")
print(f"full_map_census_terms={full_terms_seen}")
print(f"full_map_state3_redex_terms={full_state3_redex_terms}")
print(f"full_map_distinct_signatures={len(full_representatives)}")
print(f"full_map_two_step_acceptance_collision={full_two_step_collision is not None}")
print(f"full_map_transition_collision={full_transition_collision is not None}")
if full_transition_collision is not None:
    left, right, left_next, right_next = full_transition_collision
    print(f"full_map_transition_left={compact(left)}")
    print(f"full_map_transition_right={compact(right)}")
    print(f"full_map_transition_shared_signature={full_signature(left)}")
    print(f"full_map_transition_left_redex_addresses={redex_addresses(left)}")
    print(f"full_map_transition_right_redex_addresses={redex_addresses(right)}")
    print(f"full_map_transition_left_successors="
          f"{sorted(((compact(t), signature(t)) for t, _ in steps(left)), key=lambda x: x[0])}")
    print(f"full_map_transition_right_successors="
          f"{sorted(((compact(t), signature(t)) for t, _ in steps(right)), key=lambda x: x[0])}")
    if full_signature(left) != full_signature(right):
        raise SystemExit("reported transition sources do not share full signature")
    if left_next == right_next:
        raise SystemExit("reported transition successor sets are equal")
    for source in (left, right):
        if set(steps(source)) != set(explicit_steps(source)):
            raise SystemExit("full-map transition witness disagrees with redex addresses")
    print("full_map_transition_witness_explicitly_verified=True")

# Test whether retaining exact addresses as well as event maps determines the
# next full-map event signatures on the same finite domain.
addressed_representatives = {}
addressed_transition_collision = None
addressed_terms_seen = 0
for n in range(1, full_max_leaves + 1):
    for hole_count in (0, 1):
        for term in terms(n, hole_count):
            addressed_terms_seen += 1
            if state(term) != 3 or not outcomes(term):
                continue
            sig_addressed = addressed_full_signature(term)
            previous = addressed_representatives.get(sig_addressed)
            if previous is None:
                addressed_representatives[sig_addressed] = term
                continue
            left_next = frozenset(
                full_signature(successor)
                for successor, _ in steps(previous)
            )
            right_next = frozenset(
                full_signature(successor)
                for successor, _ in steps(term)
            )
            if left_next != right_next:
                addressed_transition_collision = (
                    previous, term, left_next, right_next
                )
                break
        if addressed_transition_collision is not None:
            break
    if addressed_transition_collision is not None:
        break
print(f"addressed_census_leaf_cap={full_max_leaves}")
print(f"addressed_census_terms={addressed_terms_seen}")
print(f"addressed_distinct_signatures={len(addressed_representatives)}")
print(f"addressed_transition_collision="
      f"{addressed_transition_collision is not None}")
if addressed_transition_collision is not None:
    left, right, left_next, right_next = addressed_transition_collision
    print(f"addressed_transition_left={compact(left)}")
    print(f"addressed_transition_right={compact(right)}")
    print(f"addressed_transition_shared_signature="
          f"{addressed_full_signature(left)}")
    print(f"addressed_transition_left_successors="
          f"{sorted(((compact(t), full_signature(t)) for t, _ in steps(left)), key=lambda x: x[0])}")
    print(f"addressed_transition_right_successors="
          f"{sorted(((compact(t), full_signature(t)) for t, _ in steps(right)), key=lambda x: x[0])}")
    if addressed_full_signature(left) != addressed_full_signature(right):
        raise SystemExit("reported addressed sources do not share signature")
    if left_next == right_next:
        raise SystemExit("reported addressed transition sets are equal")
    for source in (left, right):
        if set(steps(source)) != set(explicit_steps(source)):
            raise SystemExit("addressed transition disagrees with explicit redexes")
    print("addressed_transition_witness_explicitly_verified=True")

# Try a finite argument-shape refinement: retain each redex argument's head
# leaf and left-spine arity, capped at three, in addition to exact addresses
# and full context maps.
spined_representatives = {}
spined_transition_collision = None
spined_terms_seen = 0
for n in range(1, full_max_leaves + 1):
    for hole_count in (0, 1):
        for term in terms(n, hole_count):
            spined_terms_seen += 1
            if state(term) != 3 or not outcomes(term):
                continue
            sig_spined = spine_augmented_signature(term)
            previous = spined_representatives.get(sig_spined)
            if previous is None:
                spined_representatives[sig_spined] = term
                continue
            left_next = frozenset(
                spine_augmented_signature(successor)
                for successor, _ in steps(previous)
            )
            right_next = frozenset(
                spine_augmented_signature(successor)
                for successor, _ in steps(term)
            )
            if left_next != right_next:
                spined_transition_collision = (previous, term)
                break
        if spined_transition_collision is not None:
            break
    if spined_transition_collision is not None:
        break
print(f"spined_census_leaf_cap={full_max_leaves}")
print(f"spined_census_terms={spined_terms_seen}")
print(f"spined_distinct_signatures={len(spined_representatives)}")
print(f"spined_transition_collision={spined_transition_collision is not None}")
if spined_transition_collision is not None:
    left, right = spined_transition_collision
    print(f"spined_transition_left={compact(left)}")
    print(f"spined_transition_right={compact(right)}")
    print(f"spined_transition_shared_signature="
          f"{spine_augmented_signature(left)}")
    print(f"spined_transition_left_successors="
          f"{sorted(((compact(t), spine_augmented_signature(t))
                      for t, _ in steps(left)), key=lambda x: x[0])}")
    print(f"spined_transition_right_successors="
          f"{sorted(((compact(t), spine_augmented_signature(t))
                      for t, _ in steps(right)), key=lambda x: x[0])}")
    if spine_augmented_signature(left) != spine_augmented_signature(right):
        raise SystemExit("spined sources do not share the reported signature")
    if (frozenset(spine_augmented_signature(t) for t, _ in steps(left))
            == frozenset(spine_augmented_signature(t) for t, _ in steps(right))):
        raise SystemExit("spined transition successor sets are equal")
    for source in (left, right):
        if set(steps(source)) != set(explicit_steps(source)):
            raise SystemExit("spined transition disagrees with explicit redexes")
    print("spined_transition_witness_explicitly_verified=True")

# Refine again with the G states of the first three arguments along each
# redex argument's left spine. This can distinguish equal arity/head profiles
# whose spine arguments occur in a different order.
spine_state_representatives = {}
spine_state_transition_collision = None
spine_state_terms_seen = 0
for n in range(1, full_max_leaves + 1):
    for hole_count in (0, 1):
        for term in terms(n, hole_count):
            spine_state_terms_seen += 1
            if state(term) != 3 or not outcomes(term):
                continue
            sig_spine_state = spine_state_signature(term)
            previous = spine_state_representatives.get(sig_spine_state)
            if previous is None:
                spine_state_representatives[sig_spine_state] = term
                continue
            left_next = frozenset(
                spine_state_signature(successor)
                for successor, _ in steps(previous)
            )
            right_next = frozenset(
                spine_state_signature(successor)
                for successor, _ in steps(term)
            )
            if left_next != right_next:
                spine_state_transition_collision = (previous, term)
                break
        if spine_state_transition_collision is not None:
            break
    if spine_state_transition_collision is not None:
        break
print(f"spine_state_census_leaf_cap={full_max_leaves}")
print(f"spine_state_census_terms={spine_state_terms_seen}")
print(f"spine_state_distinct_signatures={len(spine_state_representatives)}")
print(f"spine_state_transition_collision="
      f"{spine_state_transition_collision is not None}")
if spine_state_transition_collision is not None:
    left, right = spine_state_transition_collision
    print(f"spine_state_transition_left={compact(left)}")
    print(f"spine_state_transition_right={compact(right)}")
    print(f"spine_state_transition_shared_signature="
          f"{spine_state_signature(left)}")
    print(f"spine_state_transition_left_successors="
          f"{sorted(((compact(t), spine_state_signature(t))
                      for t, _ in steps(left)), key=lambda x: x[0])}")
    print(f"spine_state_transition_right_successors="
          f"{sorted(((compact(t), spine_state_signature(t))
                      for t, _ in steps(right)), key=lambda x: x[0])}")
    if spine_state_signature(left) != spine_state_signature(right):
        raise SystemExit("spine-state sources do not share the reported signature")
    if (frozenset(spine_state_signature(t) for t, _ in steps(left))
            == frozenset(spine_state_signature(t) for t, _ in steps(right))):
        raise SystemExit("spine-state transition successor sets are equal")
    for source in (left, right):
        if set(steps(source)) != set(explicit_steps(source)):
            raise SystemExit("spine-state transition disagrees with explicit redexes")
    print("spine_state_transition_witness_explicitly_verified=True")

# Keep one more bit of context: the side and G-state of the nearest sibling
# frame above each redex. This distinguishes an outer composed context map
# that hides different local applications at the redex boundary.
frame_representatives = {}
frame_transition_collision = None
frame_terms_seen = 0
for n in range(1, full_max_leaves + 1):
    for hole_count in (0, 1):
        for term in terms(n, hole_count):
            frame_terms_seen += 1
            if state(term) != 3 or not outcomes(term):
                continue
            sig_frame = nearest_frame_signature(term)
            previous = frame_representatives.get(sig_frame)
            if previous is None:
                frame_representatives[sig_frame] = term
                continue
            left_next = frozenset(
                nearest_frame_signature(successor)
                for successor, _ in steps(previous)
            )
            right_next = frozenset(
                nearest_frame_signature(successor)
                for successor, _ in steps(term)
            )
            if left_next != right_next:
                frame_transition_collision = (previous, term)
                break
        if frame_transition_collision is not None:
            break
    if frame_transition_collision is not None:
        break
print(f"nearest_frame_census_leaf_cap={full_max_leaves}")
print(f"nearest_frame_census_terms={frame_terms_seen}")
print(f"nearest_frame_distinct_signatures={len(frame_representatives)}")
print(f"nearest_frame_transition_collision="
      f"{frame_transition_collision is not None}")
if frame_transition_collision is not None:
    left, right = frame_transition_collision
    print(f"nearest_frame_transition_left={compact(left)}")
    print(f"nearest_frame_transition_right={compact(right)}")
    print(f"nearest_frame_transition_shared_signature="
          f"{nearest_frame_signature(left)}")
    print(f"nearest_frame_transition_left_successors="
          f"{sorted(((compact(t), nearest_frame_signature(t))
                      for t, _ in steps(left)), key=lambda x: x[0])}")
    print(f"nearest_frame_transition_right_successors="
          f"{sorted(((compact(t), nearest_frame_signature(t))
                      for t, _ in steps(right)), key=lambda x: x[0])}")
    if nearest_frame_signature(left) != nearest_frame_signature(right):
        raise SystemExit("nearest-frame sources do not share the reported signature")
    if (frozenset(nearest_frame_signature(t) for t, _ in steps(left))
            == frozenset(nearest_frame_signature(t) for t, _ in steps(right))):
        raise SystemExit("nearest-frame transition successor sets are equal")
    for source in (left, right):
        if set(steps(source)) != set(explicit_steps(source)):
            raise SystemExit("nearest-frame transition disagrees with explicit redexes")
    print("nearest_frame_transition_witness_explicitly_verified=True")

# A parameterized family shows that any fixed frame-window depth can miss an
# outer sibling that moves into the window when a redex contracts.
def right_wrap(term, count):
    for _ in range(count):
        term = app(term, "s")
    return term

frame_window_cases = 0
frame_window_verified = False
frame_window_example = None
redex_core = app(app(app("s", "s"), "s"), "s")
if g[1] != [3] * 26 or g[3] != [3] * 26:
    raise SystemExit("expected constant-3 G rows for states 1 and 3")
for frame_limit in range(1, 13):
    shared = right_wrap(redex_core, frame_limit)
    left_source = app("h", shared)
    right_source = app(app("h", "s"), shared)
    expected_source_address = ("R",) + ("L",) * frame_limit
    expected_target_address = ("R",) + ("L",) * (frame_limit - 1)
    if (redex_addresses(left_source) != [expected_source_address]
            or redex_addresses(right_source) != [expected_source_address]):
        raise SystemExit("frame-window family has an unexpected source redex")
    if (redex_profile(left_source, expected_source_address) != (0, 0, 0)
            or redex_profile(right_source, expected_source_address) != (0, 0, 0)):
        raise SystemExit("frame-window family source profile mismatch")
    left_steps = steps(left_source)
    right_steps = steps(right_source)
    if (len(left_steps) != 1 or len(right_steps) != 1
            or left_steps[0][1] != right_steps[0][1]):
        raise SystemExit("frame-window family source redex mismatch")
    if bounded_frame_signature(left_source, frame_limit) != \
            bounded_frame_signature(right_source, frame_limit):
        raise SystemExit("frame-window family sources do not match")
    if full_signature(left_source) != full_signature(right_source):
        raise SystemExit("frame-window family full source signatures differ")
    for source in (left_source, right_source):
        if not all(value == 3 for value in
                   context_map(source, expected_source_address)):
            raise SystemExit("frame-window family source map is not constant 3")
    left_target, _ = left_steps[0]
    right_target, _ = right_steps[0]
    if (redex_addresses(left_target) != [expected_target_address]
            or redex_addresses(right_target) != [expected_target_address]):
        raise SystemExit("frame-window family target redex address mismatch")
    if (redex_profile(left_target, expected_target_address) != (0, 2, 0)
            or redex_profile(right_target, expected_target_address) != (0, 2, 0)):
        raise SystemExit("frame-window family target profile mismatch")
    if (not all(value == 3 for value in
                context_map(left_target, expected_target_address))
            or not all(value == 3 for value in
                       context_map(right_target, expected_target_address))):
        raise SystemExit("frame-window family target maps are not constant 3")
    if full_signature(left_target) != full_signature(right_target):
        raise SystemExit("frame-window family targets lack a shared single event")
    if (bounded_frame_signature(left_target, frame_limit)
            == bounded_frame_signature(right_target, frame_limit)):
        raise SystemExit("fixed frame window did not distinguish target contexts")
    if (set(left_steps) != set(explicit_steps(left_source))
            or set(right_steps) != set(explicit_steps(right_source))):
        raise SystemExit("frame-window family failed explicit step audit")
    frame_window_cases += 1
    if frame_window_example is None:
        frame_window_example = (
            frame_limit, left_source, right_source, left_target, right_target
        )
frame_window_verified = frame_window_cases == 12
print(f"frame_window_depths_tested={frame_window_cases}")
print(f"frame_window_family_verified={frame_window_verified}")
if frame_window_example is not None:
    k, left_source, right_source, left_target, right_target = frame_window_example
    print(f"frame_window_example_k={k}")
    print(f"frame_window_source_left={compact(left_source)}")
    print(f"frame_window_source_right={compact(right_source)}")
    print(f"frame_window_source_signature="
          f"{bounded_frame_signature(left_source, k)}")
    print(f"frame_window_target_left={compact(left_target)}")
    print(f"frame_window_target_right={compact(right_target)}")
    print(f"frame_window_target_left_signature="
          f"{bounded_frame_signature(left_target, k)}")
    print(f"frame_window_target_right_signature="
          f"{bounded_frame_signature(right_target, k)}")
print("frame_window_family_explicitly_verified=True")

# Test whether a richer finite root spine descriptor makes the full-map event
# signature transition-closed on the bounded single-hole state-3 domain.
interface_limit = 10
interface_terms_seen = 0
interface_candidates = 0
interface_representatives = {}
interface_collision = None
for n in range(1, interface_limit + 1):
    for term in terms(n, 1):
        interface_terms_seen += 1
        if state(term) != 3 or not redex_addresses(term):
            continue
        interface_candidates += 1
        source_sig = root_interface_signature(term)
        next_sigs = frozenset(root_interface_signature(next_term)
                              for next_term, _ in steps(term))
        previous = interface_representatives.get(source_sig)
        if previous is None:
            interface_representatives[source_sig] = (term, next_sigs)
            continue
        if previous[1] != next_sigs:
            interface_collision = (previous[0], term, previous[1], next_sigs)
            break
    if interface_collision is not None:
        break
print(f"root_interface_leaf_cap={interface_limit}")
print(f"root_interface_terms_seen={interface_terms_seen}")
print(f"root_interface_candidates={interface_candidates}")
print(f"root_interface_distinct_signatures={len(interface_representatives)}")
print(f"root_interface_transition_collision="
      f"{interface_collision is not None}")
if interface_collision is not None:
    left, right, left_next, right_next = interface_collision
    print(f"root_interface_left={compact(left)}")
    print(f"root_interface_right={compact(right)}")
    print(f"root_interface_shared={root_interface_signature(left)}")
    print(f"root_interface_left_next={sorted(map(repr, left_next))}")
    print(f"root_interface_right_next={sorted(map(repr, right_next))}")
    for source in (left, right):
        if set(steps(source)) != set(explicit_steps(source)):
            raise SystemExit("root-interface source steps disagree with direct enumeration")
        for successor, _ in steps(source):
            if set(steps(successor)) != set(explicit_steps(successor)):
                raise SystemExit("root-interface successor steps disagree with direct enumeration")
    if root_interface_signature(left) != root_interface_signature(right):
        raise SystemExit("reported root-interface collision has unequal sources")
    if (frozenset(root_interface_signature(t) for t, _ in steps(left))
            == frozenset(root_interface_signature(t) for t, _ in steps(right))):
        raise SystemExit("reported root-interface collision has equal successor sets")
    print("root_interface_collision_explicitly_verified=True")
else:
    print("root_interface_domain_complete_through_leaf_cap=True")

# Lift the context transformer from G states to a finite root interface. The
# interface stores G state, spine-head kind, capped arity, and the last spine
# argument's G state. A context is represented by its exact action on every
# abstract interface state, so arbitrary frame depth is folded by composition.
Q_STATE_COUNT = 26 * 2 * 4 * 26

def q_encode(q):
    gs, kind, arity, last = q
    return (((gs * 2 + kind) * 4 + arity) * 26 + last)

def q_decode(code):
    last = code % 26
    code //= 26
    arity = code % 4
    code //= 4
    kind = code % 2
    gs = code // 2
    return (gs, kind, arity, last)

def q_value(term):
    gs = state(term)
    kind = 0 if term == "s" else 1 if term == "h" else q_value(term[0])[1]
    spine = root_spine_interface(term)
    last = spine[2][-1] if spine[2] else 0
    return (gs, kind, spine[1], last)

def q_apply(left, right):
    return (g[left[0]][right[0]], left[1], min(3, left[2] + 1), right[0])

def q_context_map(term, address):
    node = term
    frames = []
    for side in address:
        if side == "L":
            frames.append((side, q_value(node[1])))
            node = node[0]
        else:
            frames.append((side, q_value(node[0])))
            node = node[1]
    outputs = []
    for code in range(Q_STATE_COUNT):
        value = q_decode(code)
        for side, sibling in reversed(frames):
            value = q_apply(value, sibling) if side == "L" else q_apply(sibling, value)
        outputs.append(q_encode(value))
    return tuple(outputs)

def q_interface_signature(term):
    events = frozenset((tuple(q_value(arg) for arg in
                              (at(term, address)[0][0][1],
                               at(term, address)[0][1],
                               at(term, address)[1])),
                        q_context_map(term, address))
                       for address in redex_addresses(term))
    return (q_value(term), events)

def q_probe_signature(term, probe):
    """Add one event-bearing context probe at each redex occurrence."""
    events = frozenset((tuple(q_value(arg) for arg in
                              (at(term, address)[0][0][1],
                               at(term, address)[0][1],
                               at(term, address)[1])),
                        q_context_map(term, address),
                        q_interface_signature(replace_at(term, address, probe)))
                       for address in redex_addresses(term))
    return (q_value(term), events)

def q_signature_summary(sig):
    return (sig[0], tuple(sorted(profile for profile, _ in sig[1])))

def q_probe_signature_summary(sig):
    return (sig[0], tuple(sorted((local_args, q_signature_summary(probe))
                                 for local_args, _, probe in sig[1])))

def first_q_map_difference(left_events, right_events):
    for left_profile, left_map in left_events:
        for right_profile, right_map in right_events:
            if left_profile == right_profile and left_map != right_map:
                index = next(i for i, (x, y) in enumerate(zip(left_map, right_map))
                             if x != y)
                return (left_profile, index, left_map[index], right_map[index])
    return None

# Check whether this lifted transformer separates the N-R040 source collision,
# then screen the complete one-hole state-3 domain through seven leaves.
q_left = app("h", redex_core)
q_right = app("h", app(redex_core, "s"))
if root_interface_signature(q_left) != root_interface_signature(q_right):
    raise SystemExit("expected the earlier root-interface collision")
q_source_separated = q_interface_signature(q_left) != q_interface_signature(q_right)
if not q_source_separated:
    raise SystemExit("lifted context transformer did not separate N-R040 sources")
for source in (q_left, q_right):
    if set(steps(source)) != set(explicit_steps(source)):
        raise SystemExit("lifted-interface witness disagrees with direct redex enumeration")
print(f"lifted_context_interface_states={Q_STATE_COUNT}")
print(f"lifted_context_separates_NR040={q_source_separated}")
print(f"lifted_context_left_q={q_value(q_left)}")
print(f"lifted_context_right_q={q_value(q_right)}")

q_leaf_limit = 7
q_terms_seen = 0
q_candidates = 0
q_representatives = {}
q_collision = None
for n in range(1, q_leaf_limit + 1):
    for term in terms(n, 1):
        q_terms_seen += 1
        if state(term) != 3 or not redex_addresses(term):
            continue
        q_candidates += 1
        source_sig = q_interface_signature(term)
        next_sigs = frozenset(q_interface_signature(next_term)
                              for next_term, _ in steps(term))
        previous = q_representatives.get(source_sig)
        if previous is None:
            q_representatives[source_sig] = (term, next_sigs)
            continue
        if previous[1] != next_sigs:
            q_collision = (previous[0], term, previous[1], next_sigs)
            break
    if q_collision is not None:
        break
print(f"lifted_context_leaf_cap={q_leaf_limit}")
print(f"lifted_context_terms_seen={q_terms_seen}")
print(f"lifted_context_candidates={q_candidates}")
print(f"lifted_context_distinct_signatures={len(q_representatives)}")
print(f"lifted_context_transition_collision={q_collision is not None}")
if q_collision is not None:
    left, right, left_next, right_next = q_collision
    expected_left = app("s", app("h", redex_core))
    expected_right = app("s", app("h", app(redex_core, "s")))
    if left != expected_left or right != expected_right:
        raise SystemExit("lifted-interface first collision changed unexpectedly")
    print(f"lifted_context_collision_left={compact(left)}")
    print(f"lifted_context_collision_right={compact(right)}")
    print(f"lifted_context_collision_shared_summary="
          f"{q_signature_summary(q_interface_signature(left))}")
    print(f"lifted_context_collision_left_next_count={len(left_next)}")
    print(f"lifted_context_collision_right_next_count={len(right_next)}")
    print(f"lifted_context_collision_left_only_summaries="
          f"{[q_signature_summary(sig) for sig in left_next - right_next]}")
    print(f"lifted_context_collision_right_only_summaries="
          f"{[q_signature_summary(sig) for sig in right_next - left_next]}")
    left_only_events = [event for sig in left_next - right_next for event in sig[1]]
    right_only_events = [event for sig in right_next - left_next for event in sig[1]]
    print(f"lifted_context_collision_map_difference="
          f"{first_q_map_difference(left_only_events, right_only_events)}")
    for source in (left, right):
        if set(steps(source)) != set(explicit_steps(source)):
            raise SystemExit("lifted-interface collision disagrees with direct redex enumeration")
        for successor, _ in steps(source):
            if set(steps(successor)) != set(explicit_steps(successor)):
                raise SystemExit("lifted-interface successor disagrees with direct enumeration")
    print("lifted_context_collision_explicitly_verified=True")
else:
    print("lifted_context_domain_complete_through_leaf_cap=True")

# Add a finite test of each context transformer on an event-bearing probe.
# The probe has a two-argument S spine, so appending S exposes a root redex.
event_probe = app(app("s", "s"), "s")
if redex_addresses(event_probe):
    raise SystemExit("event probe unexpectedly starts with a redex")
if not redex_addresses(app(event_probe, "s")):
    raise SystemExit("event probe does not expose a redex after appending S")
probe_separates_nr041 = (
    q_probe_signature(q_collision[0], event_probe)
    != q_probe_signature(q_collision[1], event_probe)
)
if not probe_separates_nr041:
    raise SystemExit("event-bearing probe did not separate N-R041 sources")
print(f"event_bearing_probe_separates_NR041={probe_separates_nr041}")

probe_leaf_limit = 6
probe_terms_seen = 0
probe_candidates = 0
probe_representatives = {}
probe_collision = None
for n in range(1, probe_leaf_limit + 1):
    for term in terms(n, 1):
        probe_terms_seen += 1
        if state(term) != 3 or not redex_addresses(term):
            continue
        probe_candidates += 1
        source_sig = q_probe_signature(term, event_probe)
        next_sigs = frozenset(q_probe_signature(next_term, event_probe)
                              for next_term, _ in steps(term))
        previous = probe_representatives.get(source_sig)
        if previous is None:
            probe_representatives[source_sig] = (term, next_sigs)
            continue
        if previous[1] != next_sigs:
            probe_collision = (previous[0], term, previous[1], next_sigs)
            break
    if probe_collision is not None:
        break
print(f"event_probe_leaf_cap={probe_leaf_limit}")
print(f"event_probe_terms_seen={probe_terms_seen}")
print(f"event_probe_candidates={probe_candidates}")
print(f"event_probe_distinct_signatures={len(probe_representatives)}")
print(f"event_probe_transition_collision={probe_collision is not None}")
if probe_collision is not None:
    left, right, left_next, right_next = probe_collision
    print(f"event_probe_collision_left={compact(left)}")
    print(f"event_probe_collision_right={compact(right)}")
    print(f"event_probe_collision_shared_events="
          f"{len(q_probe_signature(left, event_probe)[1])}")
    print(f"event_probe_collision_left_only="
          f"{[q_probe_signature_summary(sig) for sig in left_next - right_next]}")
    print(f"event_probe_collision_right_only="
          f"{[q_probe_signature_summary(sig) for sig in right_next - left_next]}")
    for source in (left, right):
        if set(steps(source)) != set(explicit_steps(source)):
            raise SystemExit("event-probe source disagrees with direct redex enumeration")
        for successor, _ in steps(source):
            if set(steps(successor)) != set(explicit_steps(successor)):
                raise SystemExit("event-probe successor disagrees with direct redex enumeration")
    print("event_probe_collision_explicitly_verified=True")
else:
    print("event_probe_domain_complete_through_leaf_cap=True")

# Strengthen Q with the last two spine-argument G states. This is enough to
# form an exact root event at app(l,r) from the finite state of l and r.
def a0_value(term):
    if term == "s":
        return (0, 0, 0, ())
    if term == "h":
        return (1, 1, 0, ())
    return a0_apply(a0_value(term[0]), a0_value(term[1]))

def a0_apply(left, right):
    gs = g[left[0]][right[0]]
    kind = left[1]
    arity = min(3, left[2] + 1)
    tail = (left[3] + (right[0],))[-2:]
    return (gs, kind, arity, tail)

def a0_encode(value):
    gs, kind, arity, tail = value
    if arity == 0:
        tail_code = 0
    elif arity == 1:
        tail_code = 1 + tail[0]
    elif arity == 2:
        tail_code = 27 + 26 * tail[0] + tail[1]
    else:
        tail_code = 703 + 26 * tail[0] + tail[1]
    return (((gs * 2 + kind) * 4 + arity) * 1379 + tail_code)

def a0_context_map(term, address):
    node = term
    frames = []
    for side in address:
        if side == "L":
            frames.append((side, a0_value(node[1])))
            node = node[0]
        else:
            frames.append((side, a0_value(node[0])))
            node = node[1]
    outputs = []
    for gs in range(26):
        for kind in range(2):
            for arity in range(4):
                if arity == 0:
                    tails = ((),)
                elif arity == 1:
                    tails = ((a,) for a in range(26))
                else:
                    tails = ((a, b) for a in range(26) for b in range(26))
                for tail in tails:
                    value = (gs, kind, arity, tail)
                    for side, sibling in reversed(frames):
                        value = a0_apply(value, sibling) if side == "L" \
                            else a0_apply(sibling, value)
                    outputs.append(a0_encode(value))
    return tuple(outputs)

def a0_event_signature(term):
    events = frozenset((redex_profile(term, address),
                        a0_context_map(term, address))
                       for address in redex_addresses(term))
    return (a0_value(term), events)

a0_state_count = 26 * 2 * (1 + 26 + 26 * 26 + 26 * 26)
a0_left = app("s", app("h", redex_core))
a0_right = app("s", app("h", app(redex_core, "s")))
a0_left_address = ("R", "R")
a0_right_address = ("R", "R", "L")
if (len(redex_addresses(a0_left)) != 1
        or redex_addresses(a0_left) != [a0_left_address]
        or redex_addresses(a0_right) != [a0_right_address]):
    raise SystemExit("A0 context-map witness redex addresses changed")
if a0_event_signature(a0_left) != a0_event_signature(a0_right):
    raise SystemExit("A0 context maps distinguish the proposed equal source events")
a0_left_step = explicit_steps(a0_left)
a0_right_step = explicit_steps(a0_right)
if len(a0_left_step) != 1 or len(a0_right_step) != 1:
    raise SystemExit("A0 context-map witness does not have unique contractions")
a0_left_target, a0_right_target = a0_left_step[0][0], a0_right_step[0][0]
if (redex_addresses(a0_left_target)
        or redex_addresses(a0_right_target) != [("R", "R")]):
    raise SystemExit("A0 context-map witness target events changed")
if a0_event_signature(a0_left_target) == a0_event_signature(a0_right_target):
    raise SystemExit("A0 event signatures failed to distinguish successors")
print(f"two_tail_context_interface_states={a0_state_count}")
print("two_tail_source_context_maps_equal=True")
print("two_tail_source_event_signatures_equal=True")
print("two_tail_target_event_signatures_differ=True")
print("two_tail_witness_explicitly_verified=True")

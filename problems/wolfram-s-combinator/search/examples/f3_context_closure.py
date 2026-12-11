from pathlib import Path
import re

source_path = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = source_path.read_text()

table_match = re.search(r"def f3Table\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
if table_match is None:
    raise SystemExit("could not locate f3Table")
rows = [
    [int(value) for value in re.findall(r"\d+", row)]
    for row in re.findall(r"#\[([^\]]*)\]", table_match.group(1))
]
if len(rows) != 23 or any(len(row) != 23 for row in rows):
    raise SystemExit(f"unexpected f3Table shape: {len(rows)} x {[len(row) for row in rows]}")
g_table_match = re.search(r"def gTable\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
if g_table_match is None:
    raise SystemExit("could not locate gTable")
g_rows = [
    [int(value) for value in re.findall(r"\d+", row)]
    for row in re.findall(r"#\[([^\]]*)\]", g_table_match.group(1))
]
if len(g_rows) != 26 or any(len(row) != 26 for row in g_rows):
    raise SystemExit(f"unexpected gTable shape: {len(g_rows)} x {[len(row) for row in g_rows]}")
exclusion_table_match = re.search(r"def exclusionTable\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
if exclusion_table_match is None:
    raise SystemExit("could not locate exclusionTable")
exclusion_rows = [
    [int(value) for value in re.findall(r"\d+", row)]
    for row in re.findall(r"#\[([^\]]*)\]", exclusion_table_match.group(1))
]
if len(exclusion_rows) != 60 or any(len(row) != 60 for row in exclusion_rows):
    raise SystemExit(
        f"unexpected exclusionTable shape: {len(exclusion_rows)} x "
        f"{[len(row) for row in exclusion_rows]}"
    )
def parse_array(name):
    match = re.search(r"def " + name + r"\b.*?:=\s*#\[(.*?)\]", source, re.S)
    if match is None:
        raise SystemExit(f"could not locate {name}")
    return [int(value) for value in re.findall(r"\d+", match.group(1))]

exclusion_g_projection = parse_array("exclusionGProjection")
exclusion_f_projection = parse_array("exclusionFProjection")
if len(exclusion_g_projection) != 60 or len(exclusion_f_projection) != 60:
    raise SystemExit("unexpected exclusion projection shape")
g_accept_match = re.search(r"^abbrev gAccept\b.*?\((\d+)\s*:\s*Nat\)\.testBit", source, re.M)
if g_accept_match is None or int(g_accept_match.group(1)) != 67108855:
    raise SystemExit("gAccept mask differs from the audited literal")
if any(g_rows[3][state] != 3 for state in range(26)):
    raise SystemExit("G table state 3 is not absorbing under right application")
if any(g_rows[state][3] != 3 for state in range(26)):
    raise SystemExit("G table state 3 is not absorbing under left application")

def op(left, right):
    return rows[left][right]

expected_defs = {
    "f3A": ".app (.app .s .s) .s",
    "f3P": ".app (.app .s f3A) .s",
    "f3D": ".app (.app .s f3P) (.app .s (.hole 0))",
    "f3Seed": ".app (.app (.app .s (.app .s .s)) .s) f3D",
}
for name, expected in expected_defs.items():
    match = re.search(rf"^def {name} : Template := (.+)$", source, re.M)
    if match is None or match.group(1).strip() != expected:
        raise SystemExit(f"{name} definition differs from the audited expression")

s, hole = 0, 1
f3_a = op(op(s, s), s)
f3_p = op(op(s, f3_a), s)
f3_d = op(op(s, f3_p), op(s, hole))
seed_state = op(op(op(s, op(s, s)), s), f3_d)

pure = {s}
changed = True
while changed:
    changed = False
    for left in tuple(pure):
        for right in tuple(pure):
            result = op(left, right)
            if result not in pure:
                pure.add(result)
                changed = True

contexts = {seed_state}
changed = True
while changed:
    changed = False
    for context_state in tuple(contexts):
        for pure_state in pure:
            for result in (op(context_state, pure_state), op(pure_state, context_state)):
                if result not in contexts:
                    contexts.add(result)
                    changed = True

core_match = re.search(r"^abbrev f3Core\b.*?\((\d+)\s*:\s*Nat\)\.testBit", source, re.M)
if core_match is None:
    raise SystemExit("could not locate f3Core mask")
mask = int(core_match.group(1))
core = {state for state in range(23) if (mask >> state) & 1}

expected_pure = {0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12}
expected_contexts = {3, 16, 20}
expected_core = {16, 19, 20}
if pure != expected_pure or contexts != expected_contexts or core != expected_core:
    raise SystemExit(f"table changed: pure={sorted(pure)} contexts={sorted(contexts)} core={sorted(core)}")
if any(op(x, y) not in pure for x in pure for y in pure):
    raise SystemExit("pure-state set is not closed")
if any(op(c, p) not in contexts or op(p, c) not in contexts for c in contexts for p in pure):
    raise SystemExit("context-state set is not closed")
if op(16, 0) != 3 or op(0, 16) != 20 or any(op(3, p) != 3 for p in pure):
    raise SystemExit("unexpected one-step F3 context boundary profile")

# The constructive lane's base mixed-callback step, with frameLevel 0 and
# empty outer/remaining stacks, is an S/app-only term pair. This direct syntax
# embedding into Foundation.Template needs no hole interpretation.
def app(left, right):
    return (left, right)

def eval_term(term):
    if term in ("s", "hole"):
        return s if term == "s" else hole
    return op(eval_term(term[0]), eval_term(term[1]))

def eval_g_term(term):
    if term in ("s", "hole"):
        return 0 if term == "s" else 1
    return g_rows[eval_g_term(term[0])][eval_g_term(term[1])]

def eval_exclusion_term(term):
    if term in ("s", "hole"):
        return 0 if term == "s" else 1
    return exclusion_rows[eval_exclusion_term(term[0])][eval_exclusion_term(term[1])]

def symbolic_root_contract(term):
    if (isinstance(term, tuple) and isinstance(term[0], tuple)
            and isinstance(term[0][0], tuple) and term[0][0][0] == "s"):
        x, y, z = term[0][0][1], term[0][1], term[1]
        return ((x, z), (y, z))
    return None

def symbolic_lo_step(term, address=()):
    contracted = symbolic_root_contract(term)
    if contracted is not None:
        return contracted, address
    if not isinstance(term, tuple):
        return None
    left_step = symbolic_lo_step(term[0], address + ("L",))
    if left_step is not None:
        return (left_step[0], term[1]), left_step[1]
    right_step = symbolic_lo_step(term[1], address + ("R",))
    if right_step is not None:
        return (term[0], right_step[0]), right_step[1]
    return None

def symbolic_all_steps(term, address=()):
    """Enumerate every one-redex contextual SymbolicStep successor."""
    successors = []
    contracted = symbolic_root_contract(term)
    if contracted is not None:
        successors.append((contracted, address))
    if isinstance(term, tuple):
        for child, child_address in symbolic_all_steps(term[0], address + ("L",)):
            successors.append(((child, term[1]), child_address))
        for child, child_address in symbolic_all_steps(term[1], address + ("R",)):
            successors.append(((term[0], child), child_address))
    return successors

def term_at_address(term, address):
    for side in address:
        term = term[0] if side == "L" else term[1]
    return term

def symbolic_redex_addresses(term, address=()):
    """Enumerate redex positions without constructing reduct trees."""
    if not isinstance(term, tuple):
        return []
    addresses = []
    if symbolic_root_contract(term) is not None:
        addresses.append(address)
    addresses.extend(symbolic_redex_addresses(term[0], address + ("L",)))
    addresses.extend(symbolic_redex_addresses(term[1], address + ("R",)))
    return addresses

def g_context_map(term, address):
    """Return the G-table unary map induced by the context at address."""
    node = term
    path = []
    for side in address:
        if side == "L":
            path.append((side, eval_g_term(node[1])))
            node = node[0]
        else:
            path.append((side, eval_g_term(node[0])))
            node = node[1]
    mapping = tuple(range(26))
    for side, sibling_state in reversed(path):
        if side == "L":
            mapping = tuple(g_rows[state][sibling_state] for state in mapping)
        else:
            mapping = tuple(g_rows[sibling_state][state] for state in mapping)
    return mapping

def annotated_redex_context_outcomes(term):
    """Return exact (local G profile, whole-context target G) events.

    By structural induction, these are exactly all one-step redex outcomes:
    left events lift through the right sibling, right events through the left,
    and an exposed S x y prefix contributes the root contraction.
    """
    if term == "s":
        return (0, (0,), frozenset())
    if term == "hole":
        return (1, (3,), frozenset())
    left_state, left_head, left_events = annotated_redex_context_outcomes(term[0])
    right_state, _, right_events = annotated_redex_context_outcomes(term[1])
    events = {
        (profile, g_rows[image][right_state])
        for profile, image in left_events
    }
    events.update(
        (profile, g_rows[left_state][image])
        for profile, image in right_events
    )
    if left_head[0] == 0:
        head = (1, right_state)
    elif left_head[0] == 1:
        head = (2, left_head[1], right_state)
    else:
        head = (3,)
        if left_head[0] == 2:
            xz = g_rows[left_head[1]][right_state]
            yz = g_rows[left_head[2]][right_state]
            local_target = g_rows[xz][yz]
            events.add(((left_head[1], left_head[2], right_state), local_target))
    return (g_rows[left_state][right_state], head, frozenset(events))

def annotated_state_and_redex_shields(term):
    """Annotate redex shields and whether every G=3 subterm is one-step safe."""
    if term == "s":
        return (0, (0,), frozenset(), True, None)
    if term == "hole":
        return (1, (3,), frozenset(), True, None)
    left_state, left_head, left_events, left_safe, left_bad = annotated_state_and_redex_shields(term[0])
    right_state, _, right_events, right_safe, right_bad = annotated_state_and_redex_shields(term[1])
    events = {
        (profile, shielded or right_state == 3, ("L",) + address)
        for profile, shielded, address in left_events
    }
    events.update(
        (profile, shielded or left_state == 3, ("R",) + address)
        for profile, shielded, address in right_events
    )
    if left_head[0] == 0:
        head = (1, right_state)
    elif left_head[0] == 1:
        head = (2, left_head[1], right_state)
    else:
        head = (3,)
        if left_head[0] == 2:
            events.add(((left_head[1], left_head[2], right_state), False, ()))
    state = g_rows[left_state][right_state]
    own_safe = (
        state != 3
        or not any(
            profile in g_accepting_root_profiles and not shielded
            for profile, shielded, _ in events
        )
    )
    if not left_safe:
        bad = (("L",) + left_bad[0], left_bad[1], left_bad[2])
    elif not right_safe:
        bad = (("R",) + right_bad[0], right_bad[1], right_bad[2])
    elif not own_safe:
        profile, _, address = next(
            event for event in events
            if event[0] in g_accepting_root_profiles and not event[1]
        )
        bad = ((), address, profile)
    else:
        bad = None
    return (state, head, frozenset(events), left_safe and right_safe and own_safe, bad)

def g_context_has_three_sibling(term, address):
    """Check whether any sibling on this redex's outer context has G-state 3."""
    node = term
    for side in address:
        if side == "L":
            sibling_state = eval_g_term(node[1])
            node = node[0]
        else:
            sibling_state = eval_g_term(node[0])
            node = node[1]
        if sibling_state == 3:
            return True
    return False

s_term = "s"
b_term = app(s_term, s_term)
a_term = app(app(s_term, b_term), b_term)

def tower_term(level):
    return a_term if level == 0 else app(b_term, tower_term(level - 1))

frame_term = app(app(s_term, tower_term(0)), tower_term(1))
callback_source = app(frame_term, app(b_term, frame_term))
callback_destination = app(
    app(tower_term(0), app(b_term, frame_term)),
    app(tower_term(1), app(b_term, frame_term)),
)
source_state = eval_term(callback_source)
destination_state = eval_term(callback_destination)
if source_state != 3 or destination_state != 3 or source_state in core:
    raise SystemExit(
        f"unexpected base callback F3 states: {source_state} -> {destination_state}"
    )

def frame_at(level):
    return app(app(s_term, tower_term(level)), tower_term(level + 1))

def active_at(level, payload):
    return app(app(tower_term(level), payload), app(tower_term(level + 1), payload))

def b_iter(count, base):
    result = base
    for _ in range(count):
        result = app(b_term, result)
    return result

def archive_payload(count, frame_level, seed):
    return app(app(tower_term(count), app(s_term, frame_at(frame_level))), seed)

f3_a_term = app(app(s_term, s_term), s_term)
f3_p_term = app(app(s_term, f3_a_term), s_term)
f3_d_term = app(app(s_term, f3_p_term), app(s_term, "hole"))
f3_seed_term = app(
    app(app(s_term, app(s_term, s_term)), s_term), f3_d_term
)
if eval_term(f3_seed_term) != seed_state:
    raise SystemExit("F3 seed syntax evaluator disagrees with the audited F3 seed state")
right_one_hole_context = app(f3_seed_term, s_term)
left_one_hole_context = app(s_term, f3_seed_term)
g_accept_mask = 67108855
g_accepting_root_profiles = {
    (x, y, z)
    for x in range(26)
    for y in range(26)
    for z in range(26)
    if (g_accept_mask >> g_rows[g_rows[x][z]][g_rows[y][z]]) & 1
}
right_context_g_state = eval_g_term(right_one_hole_context)
left_context_g_state = eval_g_term(left_one_hole_context)
right_context_lo = symbolic_lo_step(right_one_hole_context)
if right_context_lo is None:
    raise SystemExit("f3Seed S unexpectedly has no symbolic LO step")
right_context_lo_term, right_context_lo_address = right_context_lo
right_context_lo_g_state = eval_g_term(right_context_lo_term)
seed_g_state = eval_g_term(f3_seed_term)
if seed_g_state != 3:
    raise SystemExit(f"unexpected G state for f3Seed: {seed_g_state}")

def exclusion_op(left, right):
    return exclusion_rows[left][right]

def exclusion_after_contract_at(term, address):
    """Evaluate a whole reduct by folding the local contraction through context."""
    parents = []
    node = term
    for side in address:
        if side == "L":
            parents.append(("L", eval_exclusion_term(node[1])))
            node = node[0]
        else:
            parents.append(("R", eval_exclusion_term(node[0])))
            node = node[1]
    contracted = symbolic_root_contract(node)
    if contracted is None:
        raise SystemExit("redex address does not end at a redex")
    value = eval_exclusion_term(contracted)
    for side, sibling_value in reversed(parents):
        if side == "L":
            value = exclusion_op(value, sibling_value)
        else:
            value = exclusion_op(sibling_value, value)
    return value

def exclusion_one_step_summary(term):
    """Return exact whole state, spine descriptor, and one-step target mask."""
    if term == "s":
        return (0, (0,), 0)
    if term == "hole":
        return (1, (3,), 0)
    left_state, left_head, left_targets = exclusion_one_step_summary(term[0])
    right_state, _, right_targets = exclusion_one_step_summary(term[1])
    state = exclusion_op(left_state, right_state)
    targets = 0
    bits = left_targets
    while bits:
        bit = bits & -bits
        target = bit.bit_length() - 1
        targets |= 1 << exclusion_op(target, right_state)
        bits ^= bit
    bits = right_targets
    while bits:
        bit = bits & -bits
        target = bit.bit_length() - 1
        targets |= 1 << exclusion_op(left_state, target)
        bits ^= bit
    if left_head[0] == 0:
        head = (1, right_state)
    elif left_head[0] == 1:
        head = (2, left_head[1], right_state)
    else:
        head = (3,)
        if left_head[0] == 2:
            xz = exclusion_op(left_head[1], right_state)
            yz = exclusion_op(left_head[2], right_state)
            targets |= 1 << exclusion_op(xz, yz)
    return (state, head, targets)

def annotated_state_and_redex_profiles(term):
    """Return algebra state, top S-spine descriptor, and all redex triples."""
    if term == "s":
        return (0, (0,), frozenset())
    if term == "hole":
        return (1, (3,), frozenset())
    left_state, left_head, left_profiles = annotated_state_and_redex_profiles(term[0])
    right_state, _, right_profiles = annotated_state_and_redex_profiles(term[1])
    profiles = left_profiles | right_profiles
    if left_head[0] == 0:
        head = (1, right_state)
    elif left_head[0] == 1:
        head = (2, left_head[1], right_state)
    else:
        head = (3,)
        if left_head[0] == 2:
            profiles = profiles | {(left_head[1], left_head[2], right_state)}
    return (g_rows[left_state][right_state], head, profiles)

pure_exclusion_states = {0}
changed = True
while changed:
    changed = False
    for left in tuple(pure_exclusion_states):
        for right in tuple(pure_exclusion_states):
            value = exclusion_op(left, right)
            if value not in pure_exclusion_states:
                pure_exclusion_states.add(value)
                changed = True

context_exclusion_states = {eval_exclusion_term(f3_seed_term)}
changed = True
while changed:
    changed = False
    for context_state in tuple(context_exclusion_states):
        for pure_state in pure_exclusion_states:
            for value in (exclusion_op(context_state, pure_state),
                          exclusion_op(pure_state, context_state)):
                if value not in context_exclusion_states:
                    context_exclusion_states.add(value)
                    changed = True

if any(
    exclusion_f_projection[exclusion_op(x, y)]
        != op(exclusion_f_projection[x], exclusion_f_projection[y])
    or exclusion_g_projection[exclusion_op(x, y)]
        != g_rows[exclusion_g_projection[x]][exclusion_g_projection[y]]
    for x in range(60) for y in range(60)
):
    raise SystemExit("exclusion product projections disagree with F3/G operations")
context_product_projection = {
    (exclusion_f_projection[state], exclusion_g_projection[state])
    for state in context_exclusion_states
}
if {state_f for state_f, _ in context_product_projection} != contexts:
    raise SystemExit("F3 projection of product context closure disagrees")
context_g_accepted = {
    state for state in context_exclusion_states
    if (g_accept_mask >> exclusion_g_projection[state]) & 1
}
if len(pure_exclusion_states) != 37 or len(context_exclusion_states) != 3:
    raise SystemExit(
        "unexpected exclusion product closure sizes: "
        f"pure={len(pure_exclusion_states)}, contexts={len(context_exclusion_states)}"
    )
if context_product_projection != {(3, 3), (16, 3), (20, 3)} or context_g_accepted:
    raise SystemExit(
        "unexpected one-hole product projection or accepted context state: "
        f"states={sorted(context_product_projection)}, accepted={sorted(context_g_accepted)}"
    )

# Sound finite over-approximation of arbitrary SymbolicStep transitions on
# the 60-state product algebra. Root redex triples generate abstract root-step
# pairs; closing each pair under every left/right application context gives
# all abstract contextual one-step transitions. The use of every Fin 60 state
# (including possibly unrealizable ones) intentionally over-approximates.
abstract_steps = set()
root_step_triples = {}
for x in range(60):
    for y in range(60):
        for z in range(60):
            source = exclusion_op(exclusion_op(exclusion_op(0, x), y), z)
            target = exclusion_op(exclusion_op(x, z), exclusion_op(y, z))
            abstract_steps.add((source, target))
            root_step_triples.setdefault((source, target), (x, y, z))

step_queue = list(abstract_steps)
for source, target in step_queue:
    for context_state in range(60):
        for pair in (
            (exclusion_op(source, context_state),
             exclusion_op(target, context_state)),
            (exclusion_op(context_state, source),
             exclusion_op(context_state, target)),
        ):
            if pair not in abstract_steps:
                abstract_steps.add(pair)
                step_queue.append(pair)

step_successors = [[] for _ in range(60)]
for source, target in abstract_steps:
    step_successors[source].append(target)
abstract_descendants = set(context_exclusion_states)
descendant_queue = list(abstract_descendants)
for source in descendant_queue:
    for target in step_successors[source]:
        if target not in abstract_descendants:
            abstract_descendants.add(target)
            descendant_queue.append(target)
abstract_descendant_accepting = {
    state for state in abstract_descendants
    if (g_accept_mask >> exclusion_g_projection[state]) & 1
}
state_three_starts = {
    state for state in context_exclusion_states
    if exclusion_f_projection[state] == 3 and exclusion_g_projection[state] == 3
}
if len(state_three_starts) != 1:
    raise SystemExit(f"expected one product state for (3,3), got {sorted(state_three_starts)}")
state_three_reachable = set(state_three_starts)
state_three_queue = list(state_three_starts)
for source in state_three_queue:
    for target in step_successors[source]:
        if target not in state_three_reachable:
            state_three_reachable.add(target)
            state_three_queue.append(target)
state_three_reachable_accepting = {
    state for state in state_three_reachable
    if (g_accept_mask >> exclusion_g_projection[state]) & 1
}
state_three_direct_accepted_roots = sorted(
    (target, triple)
    for (source, target), triple in root_step_triples.items()
    if source in state_three_starts
    and (g_accept_mask >> exclusion_g_projection[target]) & 1
)
root_witness_state, root_witness_triple = state_three_direct_accepted_roots[0]
root_x, root_y, root_z = root_witness_triple
if root_witness_triple != (0, 31, 1) or root_witness_state != 13:
    raise SystemExit(
        f"unexpected shortest direct state-three redex witness: "
        f"{root_witness_triple}->{root_witness_state}"
    )
state_three_redex_y_block = app(app(s_term, s_term), s_term)
state_three_redex_y = app(
    app(state_three_redex_y_block, state_three_redex_y_block),
    state_three_redex_y_block,
)
if eval_exclusion_term(state_three_redex_y) != root_y:
    raise SystemExit("explicit state-three redex Y does not evaluate to state 31")
state_three_root_witness = app(
    app(app(s_term, s_term), state_three_redex_y), "hole"
)
state_three_root_witness_target = symbolic_root_contract(state_three_root_witness)
if (eval_exclusion_term(state_three_root_witness) not in state_three_starts
        or eval_exclusion_term(state_three_root_witness_target) != root_witness_state
        or eval_term(state_three_root_witness) != 3
        or eval_g_term(state_three_root_witness) != 3
        or eval_term(state_three_root_witness_target) != 3
        or eval_g_term(state_three_root_witness_target) != 1
        or not ((g_accept_mask >> eval_g_term(state_three_root_witness_target)) & 1)):
    raise SystemExit("constructed state-three root-step witness failed exact replay")

def term_leaf_count(term):
    if term in ("s", "hole"):
        return 1
    return term_leaf_count(term[0]) + term_leaf_count(term[1])

def term_hole_count(term):
    if term in ("s", "hole"):
        return 0 if term == "s" else 1
    return term_hole_count(term[0]) + term_hole_count(term[1])

def term_compact(term):
    if term == "s":
        return "S"
    if term == "hole":
        return "h"
    return f"({term_compact(term[0])} {term_compact(term[1])})"

def g3_subtree_count(term):
    """Count occurrences of subterms whose exact G-table state is 3."""
    if term == "s":
        return (0, 0)
    if term == "hole":
        return (1, 0)
    left_state, left_count = g3_subtree_count(term[0])
    right_state, right_count = g3_subtree_count(term[1])
    state = g_rows[left_state][right_state]
    return (state, left_count + right_count + int(state == 3))

def g3_normal_subtrees(term):
    """Collect normal-form subterms whose exact G-table state is 3."""
    if term == "s":
        return (0, True, set())
    if term == "hole":
        return (1, True, set())
    left_state, left_normal, left_g3 = g3_normal_subtrees(term[0])
    right_state, right_normal, right_g3 = g3_normal_subtrees(term[1])
    state = g_rows[left_state][right_state]
    normal = (left_normal and right_normal
              and symbolic_root_contract(term) is None)
    candidates = left_g3 | right_g3
    if state == 3 and normal:
        candidates.add(term)
    return (state, normal, candidates)

state_three_root_witness_leaves = term_leaf_count(state_three_root_witness)
state_three_root_witness_holes = term_hole_count(state_three_root_witness)
state_three_root_witness_target_holes = term_hole_count(state_three_root_witness_target)
state_three_root_witness_text = (
    term_compact(state_three_root_witness)
    if state_three_root_witness_leaves <= 500 else "omitted_over_500_leaves"
)

# Explore the exact arbitrary-rewrite reduct graph of the concrete unresolved
# pure context f3Seed S, with hard depth/state/tree caps. This is a
# candidate-specific bounded check, not a claim about all pure contexts.
context_search_max_depth = 100
context_search_state_cap = 800
context_search_leaf_cap = 256
context_search_depth = {right_one_hole_context: 0}
context_search_parent = {}
context_search_queue = [right_one_hole_context]
context_search_cursor = 0
context_search_hit = None
context_search_truncated = False
context_search_truncation_reasons = set()
context_search_max_processed_depth = 0
context_search_max_leaf_count = term_leaf_count(right_one_hole_context)
while context_search_cursor < len(context_search_queue):
    current = context_search_queue[context_search_cursor]
    context_search_cursor += 1
    depth = context_search_depth[current]
    context_search_max_processed_depth = max(context_search_max_processed_depth, depth)
    if depth >= context_search_max_depth:
        continue
    for successor, address in symbolic_all_steps(current):
        if successor in context_search_depth:
            continue
        if term_leaf_count(successor) > context_search_leaf_cap:
            context_search_truncated = True
            context_search_truncation_reasons.add("leaf_cap")
            continue
        if len(context_search_depth) >= context_search_state_cap:
            context_search_truncated = True
            context_search_truncation_reasons.add("state_cap")
            break
        context_search_depth[successor] = depth + 1
        context_search_max_leaf_count = max(
            context_search_max_leaf_count, term_leaf_count(successor)
        )
        context_search_parent[successor] = (current, address)
        successor_g_state = eval_g_term(successor)
        if (g_accept_mask >> successor_g_state) & 1:
            context_search_hit = successor
            break
        context_search_queue.append(successor)
    if context_search_hit is not None or context_search_truncated:
        break

context_search_path = []
if context_search_hit is not None:
    cursor = context_search_hit
    while cursor != right_one_hole_context:
        predecessor, address = context_search_parent[cursor]
        context_search_path.append((address, cursor))
        cursor = predecessor
    context_search_path.reverse()
context_search_exhausted = (
    context_search_cursor >= len(context_search_queue)
    and not context_search_truncated
    and context_search_hit is None
)
context_search_product_states = {
    (eval_term(term), eval_g_term(term)) for term in context_search_depth
}
context_search_terms_through_depth_10 = sum(
    depth <= 10 for depth in context_search_depth.values()
)
context_reduct_profiles = set()
context_local_redex_pairs = set()
context_expanded_steps = 0
for term, depth in context_search_depth.items():
    if depth > 9:
        continue
    for successor, address in symbolic_all_steps(term):
        redex = term_at_address(term, address)
        x, y, z = redex[0][0][1], redex[0][1], redex[1]
        contracted = symbolic_root_contract(redex)
        context_reduct_profiles.add((
            eval_exclusion_term(x), eval_exclusion_term(y), eval_exclusion_term(z)
        ))
        context_local_redex_pairs.add((
            eval_exclusion_term(redex), eval_exclusion_term(contracted)
        ))
        context_expanded_steps += 1

# Audit the complete distance-10 layer once, without retaining its successors.
# This is separately bounded so the 800-state BFS cap is not raised.
context_depth10_frontier = [
    term for term, depth in context_search_depth.items() if depth == 10
]
context_depth10_step_cap = 5000
context_depth10_steps_seen = 0
context_depth10_target_product_states = set()
context_depth10_hit = None
context_depth10_truncated = False
# Validate the context fold against explicitly materialized successors on the
# already-computed shallow frontier before using it on larger reducts.
context_fold_checks = 0
for term, depth in context_search_depth.items():
    if depth > 9:
        continue
    for successor, address in symbolic_all_steps(term):
        folded = exclusion_after_contract_at(term, address)
        if folded != eval_exclusion_term(successor):
            raise SystemExit("context-fold evaluation disagrees with explicit reduct")
        context_fold_checks += 1
for term in context_depth10_frontier:
    for address in symbolic_redex_addresses(term):
        context_depth10_steps_seen += 1
        if context_depth10_steps_seen > context_depth10_step_cap:
            context_depth10_truncated = True
            break
        target_state = exclusion_after_contract_at(term, address)
        product_state = (
            exclusion_f_projection[target_state],
            exclusion_g_projection[target_state],
        )
        context_depth10_target_product_states.add(product_state)
        if (g_accept_mask >> product_state[1]) & 1:
            context_depth10_hit = (term, address, target_state)
            break
    if context_depth10_hit is not None or context_depth10_truncated:
        break
context_depth10_complete = (
    not context_depth10_truncated
    and context_depth10_hit is None
)

# Stream the exact redex-profile sets of every distance-11 reduct. The source
# ball through distance 10 is complete; successors are not retained.
context_depth11_terms_seen = 0
context_depth11_product_states = set()
context_depth11_redex_profiles = set()
context_depth11_profile_checks = 0
context_depth11_profile_match = True
context_depth11_one_step_target_states = set()
context_depth11_accepted_hit = None
context_depth11_g3_subtree_counts = []
context_depth11_proper_normal_g3_counts = []
context_one_step_validation_terms = 0
context_one_step_validation_match = True
accepted_exclusion_mask = sum(
    1 << state for state in range(60)
    if (g_accept_mask >> exclusion_g_projection[state]) & 1
)
for term in context_search_depth:
    computed = exclusion_one_step_summary(term)[2]
    direct = 0
    for successor, _ in symbolic_all_steps(term):
        direct |= 1 << eval_exclusion_term(successor)
    if computed != direct:
        context_one_step_validation_match = False
        break
    context_one_step_validation_terms += 1
context_search_g3_subtree_counts = [
    g3_subtree_count(term)[1] for term in context_search_depth
]
context_search_proper_normal_g3_counts = []
for term in context_search_depth:
    _, normal, normal_g3_subtrees = g3_normal_subtrees(term)
    context_search_proper_normal_g3_counts.append(
        len(normal_g3_subtrees) - int(normal)
    )
for term in context_depth10_frontier:
    for successor, _ in symbolic_all_steps(term):
        context_depth11_terms_seen += 1
        state, _, profiles = annotated_state_and_redex_profiles(successor)
        context_depth11_g3_subtree_counts.append(g3_subtree_count(successor)[1])
        normal_state, normal, normal_g3_subtrees = g3_normal_subtrees(successor)
        context_depth11_proper_normal_g3_counts.append(
            len(normal_g3_subtrees) - int(normal)
        )
        product_state = (eval_term(successor), state)
        context_depth11_product_states.add(product_state)
        context_depth11_redex_profiles.update(profiles)
        summary_state, _, target_mask = exclusion_one_step_summary(successor)
        if (summary_state != eval_exclusion_term(successor)
                or state != eval_g_term(successor)):
            context_depth11_profile_match = False
            break
        bits = target_mask
        while bits:
            bit = bits & -bits
            target = bit.bit_length() - 1
            context_depth11_one_step_target_states.add((
                exclusion_f_projection[target], exclusion_g_projection[target]
            ))
            bits ^= bit
        if target_mask & accepted_exclusion_mask:
            context_depth11_accepted_hit = successor
        direct_profiles = set()
        for address in symbolic_redex_addresses(successor):
            redex = term_at_address(successor, address)
            x, y, z = redex[0][0][1], redex[0][1], redex[1]
            direct_profiles.add((
                eval_g_term(x), eval_g_term(y), eval_g_term(z)
            ))
        if direct_profiles != set(profiles):
            context_depth11_profile_match = False
            break
        context_depth11_profile_checks += 1
    if not context_depth11_profile_match:
        break

# Extend the exact shortest-distance frontier one more layer without storing
# the d11/d12 term balls. Every term at distance 13 has a geodesic prefix at
# distance 10, so two concrete contractions from that complete layer followed
# by the exact one-step summary cover every d13 target.
context_depth12_summary_cap = 30000
context_depth12_summaries_seen = 0
context_depth12_summaries_truncated = False
context_depth12_summary_match = True
context_depth12_direct_validation_cap = 128
context_depth12_direct_validation_terms = 0
context_depth12_direct_validation_match = True
context_depth12_product_states = set()
context_depth13_product_states = set()
context_depth13_accepted_hit = None
context_depth12_redex_profiles = set()
context_depth12_profile_match = True
context_depth12_profile_direct_checks = 0
context_depth12_profile_direct_match = True
context_depth12_shield_maps = {}
context_depth12_shield_checks = 0
context_depth12_shield_match = True
context_depth12_unshielded_accepting_profiles = set()
context_depth12_all_g3_subterms_safe = True
context_depth12_safe_subterm_terms_seen = 0
context_depth12_unsafe_witness = None
context_depth12_unsafe_term = None
context_depth13_shield_sample_source_cap = 64
context_depth13_shield_sample_target_cap = 256
context_depth13_shield_sample_sources = 0
context_depth13_shield_sample_targets = 0
context_depth13_shield_sample_truncated = False
context_depth13_shield_sample_match = True
context_depth13_sample_unshielded_profiles = set()
context_depth13_sample_accepted_target = None
context_depth14_outcome_validation_cap = 128
context_depth14_outcome_validation_terms = 0
context_depth14_outcome_validation_match = True
context_depth14_target_g_states = set()
context_depth14_accepted_hit = None
for term in context_depth10_frontier:
    for source11, _ in symbolic_all_steps(term):
        for source12, _ in symbolic_all_steps(source11):
            if context_depth12_summaries_seen >= context_depth12_summary_cap:
                context_depth12_summaries_truncated = True
                break
            context_depth12_summaries_seen += 1
            source12_state, _, target_mask = exclusion_one_step_summary(source12)
            if source12_state != eval_exclusion_term(source12):
                context_depth12_summary_match = False
                break
            profile_state, _, shield_events, all_g3_subterms_safe, unsafe_witness = annotated_state_and_redex_shields(source12)
            profiles = {profile for profile, _, _ in shield_events}
            if profile_state != eval_g_term(source12):
                context_depth12_profile_match = False
                break
            context_depth12_redex_profiles.update(profiles)
            context_depth12_safe_subterm_terms_seen += 1
            if not all_g3_subterms_safe:
                context_depth12_all_g3_subterms_safe = False
                if context_depth12_unsafe_witness is None:
                    subterm_path, redex_path, profile = unsafe_witness
                    redex_address = subterm_path + redex_path
                    source_leaf_count = term_leaf_count(source12)
                    redex = term_at_address(source12, redex_address)
                    local_target = g_rows[g_rows[profile[0]][profile[2]]][g_rows[profile[1]][profile[2]]]
                    context_depth12_unsafe_witness = (
                        subterm_path,
                        redex_path,
                        profile,
                        eval_g_term(term_at_address(source12, subterm_path)),
                        eval_g_term(redex),
                        local_target,
                        g_context_has_three_sibling(source12, redex_address),
                        g_context_map(source12, redex_address)[local_target],
                        source_leaf_count,
                        term_compact(source12) if source_leaf_count <= 500 else "omitted_over_500_leaves",
                    )
                    context_depth12_unsafe_term = source12
            context_depth12_unshielded_accepting_profiles.update(
                profile for profile, shielded, _ in shield_events
                if profile in g_accepting_root_profiles and not shielded
            )
            needs_shield_profile_sample = any(
                profile in g_accepting_root_profiles
                and profile not in context_depth12_shield_maps
                for profile in profiles
            )
            if (context_depth12_direct_validation_terms < context_depth12_direct_validation_cap
                    or needs_shield_profile_sample):
                direct_mask = 0
                for target_term, _ in symbolic_all_steps(source12):
                    direct_mask |= 1 << eval_exclusion_term(target_term)
                if direct_mask != target_mask:
                    context_depth12_direct_validation_match = False
                    break
                direct_profile_shields = set()
                for address in symbolic_redex_addresses(source12):
                    redex = term_at_address(source12, address)
                    x, y, z = redex[0][0][1], redex[0][1], redex[1]
                    profile = (
                        eval_g_term(x), eval_g_term(y), eval_g_term(z)
                    )
                    shielded = g_context_has_three_sibling(source12, address)
                    direct_profile_shields.add((profile, shielded, address))
                    if profile in g_accepting_root_profiles:
                        if not shielded:
                            context_depth12_shield_match = False
                            break
                        context_map = g_context_map(source12, address)
                        local_source = eval_g_term(redex)
                        local_target = g_rows[g_rows[profile[0]][profile[2]]][g_rows[profile[1]][profile[2]]]
                        whole_state = eval_g_term(source12)
                        if (context_map[local_source] != whole_state
                                or context_map[local_target] != whole_state
                                or any(state != 3 for state in context_map)):
                            context_depth12_shield_match = False
                            break
                        context_depth12_shield_maps.setdefault(profile, set()).add(context_map)
                        context_depth12_shield_checks += 1
                if not context_depth12_shield_match:
                    break
                if direct_profile_shields != set(shield_events):
                    context_depth12_profile_direct_match = False
                    break
                context_depth12_profile_direct_checks += 1
                context_depth12_direct_validation_terms += 1
            if context_depth13_shield_sample_sources < context_depth13_shield_sample_source_cap:
                context_depth13_shield_sample_sources += 1
                for target_term, _ in symbolic_all_steps(source12):
                    if context_depth13_shield_sample_targets >= context_depth13_shield_sample_target_cap:
                        context_depth13_shield_sample_truncated = True
                        break
                    context_depth13_shield_sample_targets += 1
                    target_state, _, target_events, _, _ = annotated_state_and_redex_shields(target_term)
                    if target_state != eval_g_term(target_term):
                        context_depth13_shield_sample_match = False
                        break
                    direct_events = set()
                    direct_outcomes = set()
                    for address in symbolic_redex_addresses(target_term):
                        redex = term_at_address(target_term, address)
                        x, y, z = redex[0][0][1], redex[0][1], redex[1]
                        profile = (eval_g_term(x), eval_g_term(y), eval_g_term(z))
                        shielded = g_context_has_three_sibling(target_term, address)
                        direct_events.add((profile, shielded, address))
                        if context_depth14_outcome_validation_terms < context_depth14_outcome_validation_cap:
                            local_target = g_rows[g_rows[profile[0]][profile[2]]][g_rows[profile[1]][profile[2]]]
                            whole_target = g_context_map(target_term, address)[local_target]
                            direct_outcomes.add((profile, whole_target))
                            context_depth14_target_g_states.add(whole_target)
                            if (g_accept_mask >> whole_target) & 1:
                                product_target = exclusion_after_contract_at(target_term, address)
                                context_depth14_accepted_hit = (
                                    term_compact(target_term) if term_leaf_count(target_term) <= 500 else "omitted_over_500_leaves",
                                    address,
                                    profile,
                                    whole_target,
                                    exclusion_f_projection[product_target],
                                    exclusion_g_projection[product_target],
                                )
                        if profile in g_accepting_root_profiles and not shielded:
                            local_target = g_rows[g_rows[profile[0]][profile[2]]][g_rows[profile[1]][profile[2]]]
                            whole_target = g_context_map(target_term, address)[local_target]
                            context_depth13_sample_unshielded_profiles.add(profile)
                            if (g_accept_mask >> whole_target) & 1:
                                context_depth13_sample_accepted_target = (
                                    target_term, address, profile, whole_target
                                )
                    if direct_events != set(target_events):
                        context_depth13_shield_sample_match = False
                        break
                    if context_depth14_outcome_validation_terms < context_depth14_outcome_validation_cap:
                        outcome_state, _, outcome_events = annotated_redex_context_outcomes(target_term)
                        if outcome_state != target_state or outcome_events != direct_outcomes:
                            context_depth14_outcome_validation_match = False
                            break
                        context_depth14_outcome_validation_terms += 1
                if not context_depth13_shield_sample_match:
                    break
            product_state = (
                exclusion_f_projection[source12_state],
                exclusion_g_projection[source12_state],
            )
            context_depth12_product_states.add(product_state)
            bits = target_mask
            while bits:
                bit = bits & -bits
                target = bit.bit_length() - 1
                target_product = (
                    exclusion_f_projection[target],
                    exclusion_g_projection[target],
                )
                context_depth13_product_states.add(target_product)
                if (g_accept_mask >> target_product[1]) & 1:
                    context_depth13_accepted_hit = source12
                bits ^= bit
        if (context_depth12_summaries_truncated
                or not context_depth12_summary_match):
            break
    if (context_depth12_summaries_truncated
            or not context_depth12_summary_match):
        break
context_depth13_complete = (
    not context_depth12_summaries_truncated
    and context_depth12_summary_match
    and context_depth12_direct_validation_match
    and context_depth12_profile_match
    and context_depth12_profile_direct_match
    and context_depth12_shield_match
    and not context_depth12_unshielded_accepting_profiles
    and context_depth12_direct_validation_terms >= context_depth12_direct_validation_cap
    and context_depth12_profile_direct_checks >= context_depth12_direct_validation_cap
    and (context_depth12_redex_profiles & g_accepting_root_profiles)
        <= context_depth12_shield_maps.keys()
)

# Continue only the concrete 146-leaf witness that refutes hereditary
# shielding. Its exact three-step neighborhood can expose a nearby accepted
# reduct without broadening the global frontier or its resource ceiling.
context_unsafe_first_edges = 0
context_unsafe_second_edges = 0
context_unsafe_third_edges = 0
context_unsafe_bounded_states = set()
context_unsafe_bounded_accepted_hit = None
context_unsafe_bounded_hit_depth = None
if context_depth12_unsafe_term is not None:
    for first, first_address in symbolic_all_steps(context_depth12_unsafe_term):
        context_unsafe_first_edges += 1
        first_state = eval_g_term(first)
        context_unsafe_bounded_states.add(first_state)
        if (g_accept_mask >> first_state) & 1:
            context_unsafe_bounded_accepted_hit = (
                1, first_address, term_compact(first)
            )
            context_unsafe_bounded_hit_depth = 1
            break
        for second, second_address in symbolic_all_steps(first):
            context_unsafe_second_edges += 1
            second_state = eval_g_term(second)
            context_unsafe_bounded_states.add(second_state)
            if (g_accept_mask >> second_state) & 1:
                context_unsafe_bounded_accepted_hit = (
                    2, first_address, second_address, term_compact(second)
                )
                context_unsafe_bounded_hit_depth = 2
                break
            for third, third_address in symbolic_all_steps(second):
                context_unsafe_third_edges += 1
                third_state = eval_g_term(third)
                context_unsafe_bounded_states.add(third_state)
                if (g_accept_mask >> third_state) & 1:
                    context_unsafe_bounded_accepted_hit = (
                        3, first_address, second_address, third_address,
                        term_compact(third)
                    )
                    context_unsafe_bounded_hit_depth = 3
                    break
            if context_unsafe_bounded_accepted_hit is not None:
                break
        if context_unsafe_bounded_accepted_hit is not None:
            break

# Follow the actual deterministic strict-LO orbit separately. This single
# path is capped by 100 contractions and 10,000 S/hole leaves; it is not a
# completeness claim for arbitrary SymbolicSteps.
context_lo_max_steps = 100
context_lo_leaf_cap = 10000
context_lo_term = right_one_hole_context
context_lo_steps = 0
context_lo_max_leaf_count = term_leaf_count(context_lo_term)
context_lo_product_states = {(eval_term(context_lo_term), eval_g_term(context_lo_term))}
context_lo_hit = None
context_lo_stopped_by_leaf_cap = False
context_lo_normal = False
context_lo_last_address = ()
for index in range(1, context_lo_max_steps + 1):
    lo_result = symbolic_lo_step(context_lo_term)
    if lo_result is None:
        context_lo_normal = True
        break
    context_lo_term, context_lo_last_address = lo_result
    context_lo_steps = index
    leaf_count = term_leaf_count(context_lo_term)
    context_lo_max_leaf_count = max(context_lo_max_leaf_count, leaf_count)
    product_state = (eval_term(context_lo_term), eval_g_term(context_lo_term))
    context_lo_product_states.add(product_state)
    if (g_accept_mask >> product_state[1]) & 1:
        context_lo_hit = context_lo_term
        break
    if leaf_count > context_lo_leaf_cap:
        context_lo_stopped_by_leaf_cap = True
        break

state_three_abstract_path = []
if state_three_reachable_accepting:
    path_parent = {next(iter(state_three_starts)): None}
    path_queue = list(path_parent)
    goal = None
    for source in path_queue:
        if (g_accept_mask >> exclusion_g_projection[source]) & 1:
            goal = source
            break
        for target in step_successors[source]:
            if target not in path_parent:
                path_parent[target] = source
                path_queue.append(target)
    if goal is None:
        raise SystemExit("accepted abstract descendant missing from BFS")
    while goal is not None:
        state_three_abstract_path.append(goal)
        goal = path_parent[goal]
    state_three_abstract_path.reverse()

# Representative exact endpoints from C-R001 and C-R002/C-Q001, with the
# smallest count-one zero-stack handoff (target=0, levels=[]).
growth_base = frame_at(1)
growth_source = active_at(1, b_iter(1, growth_base))
growth_destination = active_at(1, b_iter(2, growth_base))
counter_seed = app(tower_term(0), frame_at(1))
counter_payload = archive_payload(1, 1, counter_seed)
counter_source = active_at(1, counter_payload)
two_zero_seed = app(tower_term(0), counter_seed)
two_zero_payload = archive_payload(1, 1, two_zero_seed)
two_zero_counter_source = active_at(1, two_zero_payload)
two_zero_counter_reentry = active_at(1, two_zero_seed)
handoff_growth_destination = active_at(1, b_iter(2, frame_at(1)))
growth_states = (eval_term(growth_source), eval_term(growth_destination))
counter_states = (eval_term(two_zero_counter_source), eval_term(two_zero_counter_reentry))
composite_states = (eval_term(counter_source), eval_term(handoff_growth_destination))
if any(state != 3 for pair in (growth_states, counter_states, composite_states) for state in pair):
    raise SystemExit(
        "unexpected representative B06 F3 states: "
        f"increment={growth_states}, counter={counter_states}, composite={composite_states}"
    )

print(f"f3_table_shape={len(rows)}x{len(rows[0])}")
print(f"g_table_shape={len(g_rows)}x{len(g_rows[0])}")
print(f"exclusion_table_shape={len(exclusion_rows)}x{len(exclusion_rows[0])}")
print(f"f3_seed_state={seed_state}")
print(f"pure_states={sorted(pure)}")
print(f"pure_context_states={sorted(contexts)}")
print(f"f3_core_states={sorted(core)}")
print(f"context_states_in_core={sorted(contexts & core)}")
print(f"context_states_outside_core={sorted(contexts - core)}")
print("one_step_context_examples=(16,0)->3,(0,16)->20")
print(f"right_extensions_of_state3={sorted({op(3, p) for p in pure})}")
print(f"f3_seed_right_s_g_state={right_context_g_state}")
print(f"f3_seed_right_s_g_accepts={bool((g_accept_mask >> right_context_g_state) & 1)}")
print(f"f3_seed_left_s_g_state={left_context_g_state}")
print(f"f3_seed_left_s_g_accepts={bool((g_accept_mask >> left_context_g_state) & 1)}")
print(f"f3_seed_right_s_lo_address={''.join(right_context_lo_address) or 'root'}")
print(f"f3_seed_right_s_lo_g_state={right_context_lo_g_state}")
print(f"f3_seed_right_s_lo_g_accepts={bool((g_accept_mask >> right_context_lo_g_state) & 1)}")
print(f"f3_seed_g_state={seed_g_state}")
print("g_left_and_right_extensions_of_state3=[3]")
print(f"exclusion_pure_state_count={len(pure_exclusion_states)}")
print(f"exclusion_one_hole_context_state_count={len(context_exclusion_states)}")
print(f"exclusion_one_hole_context_product_states={sorted(context_product_projection)}")
print(f"exclusion_one_hole_context_accepting_state_count={len(context_g_accepted)}")
print(f"abstract_contextual_step_pair_count={len(abstract_steps)}")
print(f"abstract_f3_context_descendant_state_count={len(abstract_descendants)}")
print(f"abstract_f3_context_descendant_accepting_states={sorted(abstract_descendant_accepting)}")
print(f"abstract_state_three_seed={sorted(state_three_starts)}")
print(f"abstract_state_three_descendant_count={len(state_three_reachable)}")
print(f"abstract_state_three_accepting_descendants={sorted(state_three_reachable_accepting)}")
print(f"abstract_state_three_shortest_accepting_path={state_three_abstract_path}")
print(f"abstract_state_three_direct_accepted_root_triples={state_three_direct_accepted_roots}")
print(f"state_three_root_step_witness_triple={root_witness_triple}")
print(f"state_three_root_step_witness_states={eval_exclusion_term(state_three_root_witness)}->{root_witness_state}")
print(f"state_three_root_step_witness_g_target={eval_g_term(state_three_root_witness_target)}")
print(f"state_three_root_step_witness_f3_states={eval_term(state_three_root_witness)}->{eval_term(state_three_root_witness_target)}")
print(f"state_three_root_step_witness_holes={state_three_root_witness_holes}->{state_three_root_witness_target_holes}")
print(f"state_three_root_step_witness_leaf_count={state_three_root_witness_leaves}")
print(f"state_three_root_step_witness_term={state_three_root_witness_text}")
print(f"f3_seed_s_reduct_bfs_depth={context_search_max_depth}")
print(f"f3_seed_s_reduct_bfs_unique_terms={len(context_search_depth)}")
print(f"f3_seed_s_reduct_bfs_truncated={context_search_truncated}")
print(f"f3_seed_s_reduct_bfs_exhausted={context_search_exhausted}")
print(f"f3_seed_s_reduct_bfs_max_processed_depth={context_search_max_processed_depth}")
print(f"f3_seed_s_reduct_bfs_depth_histogram={sorted((depth, sum(d == depth for d in context_search_depth.values())) for depth in set(context_search_depth.values()))}")
print(f"f3_seed_s_reduct_bfs_terms_through_depth_10={context_search_terms_through_depth_10}")
print(f"f3_seed_s_reduct_bfs_max_leaves={context_search_max_leaf_count}")
print(f"f3_seed_s_reduct_bfs_truncation_reasons={sorted(context_search_truncation_reasons)}")
print(f"f3_seed_s_reduct_bfs_product_states={sorted(context_search_product_states)}")
print(f"f3_seed_s_reduct_bfs_expanded_step_count_through_depth_9={context_expanded_steps}")
print(f"f3_seed_s_reduct_bfs_unique_redex_argument_profiles={len(context_reduct_profiles)}")
print(f"f3_seed_s_reduct_bfs_redex_argument_profiles={sorted(context_reduct_profiles)}")
print(f"f3_seed_s_reduct_bfs_witness_redex_profile_seen={root_witness_triple in context_reduct_profiles}")
print(f"f3_seed_s_reduct_bfs_unique_local_redex_pairs={len(context_local_redex_pairs)}")
print(f"f3_seed_s_reduct_bfs_local_redex_pairs={sorted(context_local_redex_pairs)}")
print(f"f3_seed_s_reduct_bfs_local_redex_pair_projections={sorted((pair, (exclusion_f_projection[pair[0]], exclusion_g_projection[pair[0]]), (exclusion_f_projection[pair[1]], exclusion_g_projection[pair[1]])) for pair in context_local_redex_pairs)}")
print(f"f3_seed_s_reduct_bfs_accepted_hit={context_search_hit is not None}")
if context_search_hit is not None:
    print(f"f3_seed_s_reduct_bfs_hit_depth={context_search_depth[context_search_hit]}")
    print(f"f3_seed_s_reduct_bfs_hit_g_state={eval_g_term(context_search_hit)}")
    print(f"f3_seed_s_reduct_bfs_path_addresses={[''.join(address) or 'root' for address, _ in context_search_path]}")
    print(f"f3_seed_s_reduct_bfs_hit_term={term_compact(context_search_hit)}")
print(f"f3_seed_s_distance10_frontier_terms={len(context_depth10_frontier)}")
print(f"f3_seed_s_context_fold_validation_checks={context_fold_checks}")
print(f"f3_seed_s_distance10_frontier_steps_seen={context_depth10_steps_seen}")
print("f3_seed_s_distance10_frontier_successors_materialized=False")
print(f"f3_seed_s_distance10_frontier_target_product_states={sorted(context_depth10_target_product_states)}")
print(f"f3_seed_s_distance10_frontier_truncated={context_depth10_truncated}")
print(f"f3_seed_s_distance10_frontier_complete={context_depth10_complete}")
print(f"f3_seed_s_distance10_frontier_accepted_hit={context_depth10_hit is not None}")
print(f"f3_seed_s_distance11_terms_seen={context_depth11_terms_seen}")
print(f"f3_seed_s_distance11_product_states={sorted(context_depth11_product_states)}")
print(f"f3_seed_s_distance11_redex_profiles={sorted(context_depth11_redex_profiles)}")
print(f"f3_seed_s_distance11_locally_accepting_profiles={sorted((profile, g_rows[g_rows[profile[0]][profile[2]]][g_rows[profile[1]][profile[2]]]) for profile in context_depth11_redex_profiles & g_accepting_root_profiles)}")
print(f"f3_seed_s_distance11_profile_checks={context_depth11_profile_checks}")
print(f"f3_seed_s_distance11_profile_match={context_depth11_profile_match}")
print(f"f3_seed_s_distance11_accepting_redex_profile_seen={root_witness_triple in context_depth11_redex_profiles}")
print(f"f3_seed_s_one_step_summary_validation_terms={context_one_step_validation_terms}")
print(f"f3_seed_s_one_step_summary_validation_match={context_one_step_validation_match}")
print(f"f3_seed_s_distance11_one_step_target_product_states={sorted(context_depth11_one_step_target_states)}")
print(f"f3_seed_s_distance11_one_step_accepted_hit={context_depth11_accepted_hit is not None}")
print(f"f3_seed_s_distance12_summary_sources={context_depth12_summaries_seen}")
print(f"f3_seed_s_distance12_summary_cap={context_depth12_summary_cap}")
print(f"f3_seed_s_distance12_summary_truncated={context_depth12_summaries_truncated}")
print(f"f3_seed_s_distance12_summary_match={context_depth12_summary_match}")
print(f"f3_seed_s_distance12_direct_validation_terms={context_depth12_direct_validation_terms}")
print(f"f3_seed_s_distance12_direct_validation_match={context_depth12_direct_validation_match}")
print(f"f3_seed_s_distance12_profile_match={context_depth12_profile_match}")
print(f"f3_seed_s_distance12_profile_direct_checks={context_depth12_profile_direct_checks}")
print(f"f3_seed_s_distance12_profile_direct_match={context_depth12_profile_direct_match}")
print(f"f3_seed_s_distance12_shield_checks={context_depth12_shield_checks}")
print(f"f3_seed_s_distance12_shield_match={context_depth12_shield_match}")
print(f"f3_seed_s_distance12_unshielded_accepting_profiles={sorted(context_depth12_unshielded_accepting_profiles)}")
print(f"f3_seed_s_distance12_all_g3_subterms_safe={context_depth12_all_g3_subterms_safe}")
print(f"f3_seed_s_distance12_safe_subterm_terms_seen={context_depth12_safe_subterm_terms_seen}")
print(f"f3_seed_s_distance12_first_unsafe_g3_subterm_witness={context_depth12_unsafe_witness}")
print(f"f3_seed_s_distance13_shield_sample_sources={context_depth13_shield_sample_sources}")
print(f"f3_seed_s_distance13_shield_sample_targets={context_depth13_shield_sample_targets}")
print(f"f3_seed_s_distance13_shield_sample_target_cap={context_depth13_shield_sample_target_cap}")
print(f"f3_seed_s_distance13_shield_sample_truncated={context_depth13_shield_sample_truncated}")
print(f"f3_seed_s_distance13_shield_sample_match={context_depth13_shield_sample_match}")
print(f"f3_seed_s_distance13_sample_unshielded_profiles={sorted(context_depth13_sample_unshielded_profiles)}")
print(f"f3_seed_s_distance13_sample_accepted_target={context_depth13_sample_accepted_target is not None}")
print(f"f3_seed_s_distance14_outcome_validation_terms={context_depth14_outcome_validation_terms}")
print(f"f3_seed_s_distance14_outcome_validation_match={context_depth14_outcome_validation_match}")
print(f"f3_seed_s_distance14_target_g_states={sorted(context_depth14_target_g_states)}")
print(f"f3_seed_s_distance14_accepted_hit={context_depth14_accepted_hit}")
print(f"f3_seed_s_unsafe_witness_leaves={term_leaf_count(context_depth12_unsafe_term) if context_depth12_unsafe_term is not None else None}")
print(f"f3_seed_s_unsafe_witness_g_state={eval_g_term(context_depth12_unsafe_term) if context_depth12_unsafe_term is not None else None}")
print(f"f3_seed_s_unsafe_witness_depth1_edges={context_unsafe_first_edges}")
print(f"f3_seed_s_unsafe_witness_depth2_edges={context_unsafe_second_edges}")
print(f"f3_seed_s_unsafe_witness_depth3_edges={context_unsafe_third_edges}")
print(f"f3_seed_s_unsafe_witness_bounded_g_states={sorted(context_unsafe_bounded_states)}")
print(f"f3_seed_s_unsafe_witness_bounded_accepted_hit={context_unsafe_bounded_accepted_hit}")
print(f"f3_seed_s_distance12_distinct_shield_maps={sum(len(maps) for maps in context_depth12_shield_maps.values())}")
print(f"f3_seed_s_distance12_shield_map_counts={sorted((profile, len(maps)) for profile, maps in context_depth12_shield_maps.items() if maps)}")
print(f"f3_seed_s_distance12_shield_map_values={sorted((profile, sorted(maps)) for profile, maps in context_depth12_shield_maps.items() if maps)}")
print(f"f3_seed_s_distance12_redex_profile_count={len(context_depth12_redex_profiles)}")
print(f"f3_seed_s_distance12_redex_profiles={sorted(context_depth12_redex_profiles)}")
print(f"f3_seed_s_distance12_locally_accepting_profiles={sorted((profile, g_rows[g_rows[profile[0]][profile[2]]][g_rows[profile[1]][profile[2]]]) for profile in context_depth12_redex_profiles & g_accepting_root_profiles)}")
print(f"f3_seed_s_distance12_accepting_redex_profile_seen={root_witness_triple in context_depth12_redex_profiles}")
print(f"f3_seed_s_distance12_product_states={sorted(context_depth12_product_states)}")
print(f"f3_seed_s_distance13_one_step_target_product_states={sorted(context_depth13_product_states)}")
print(f"f3_seed_s_distance13_complete={context_depth13_complete}")
print(f"f3_seed_s_distance13_accepted_hit={context_depth13_accepted_hit is not None}")
print(f"f3_seed_s_ball10_g3_subtree_count_range={(min(context_search_g3_subtree_counts), max(context_search_g3_subtree_counts))}")
print(f"f3_seed_s_ball10_without_proper_g3_subterm={sum(count == 1 for count in context_search_g3_subtree_counts)}")
print(f"f3_seed_s_distance11_g3_subtree_count_range={(min(context_depth11_g3_subtree_counts), max(context_depth11_g3_subtree_counts))}")
print(f"f3_seed_s_distance11_without_proper_g3_subterm={sum(count == 1 for count in context_depth11_g3_subtree_counts)}")
print(f"f3_seed_s_ball10_proper_normal_g3_subtree_count_range={(min(context_search_proper_normal_g3_counts), max(context_search_proper_normal_g3_counts))}")
print(f"f3_seed_s_ball10_without_proper_normal_g3_subtree={sum(count == 0 for count in context_search_proper_normal_g3_counts)}")
print(f"f3_seed_s_distance11_proper_normal_g3_subtree_count_range={(min(context_depth11_proper_normal_g3_counts), max(context_depth11_proper_normal_g3_counts))}")
print(f"f3_seed_s_distance11_without_proper_normal_g3_subtree={sum(count == 0 for count in context_depth11_proper_normal_g3_counts)}")
print(f"f3_seed_s_lo_steps={context_lo_steps}")
print(f"f3_seed_s_lo_product_states={sorted(context_lo_product_states)}")
print(f"f3_seed_s_lo_max_leaves={context_lo_max_leaf_count}")
print(f"f3_seed_s_lo_final_hole_count={term_hole_count(context_lo_term)}")
print(f"f3_seed_s_lo_last_address={''.join(context_lo_last_address) or 'root'}")
print(f"f3_seed_s_lo_accepted_hit={context_lo_hit is not None}")
print(f"f3_seed_s_lo_normal={context_lo_normal}")
print(f"f3_seed_s_lo_leaf_cap_stopped={context_lo_stopped_by_leaf_cap}")
print(f"base_callback_source_state={source_state}")
print(f"base_callback_destination_state={destination_state}")
print("base_callback_states_in_f3_core=False")
print(f"b06_increment_states_i1_m0_empty={growth_states}")
print(f"b06_counter_reentry_states_two_zero_stack={counter_states}")
print(f"b06_counter_to_growth_states_minimal_zero={composite_states}")
print("b06_sample_terms_are_pure_s=True")

if (not context_depth10_complete
        or context_depth12_unsafe_term is None
        or term_leaf_count(context_depth12_unsafe_term) != 146
        or eval_g_term(context_depth12_unsafe_term) != 3
        or context_depth11_terms_seen != context_depth10_steps_seen
        or context_depth11_profile_checks != context_depth11_terms_seen
        or not context_depth11_profile_match
        or context_one_step_validation_terms != len(context_search_depth)
        or not context_one_step_validation_match
        or context_depth11_product_states != {(3, 3)}
        or context_depth11_one_step_target_states != {(3, 3)}
        or context_depth11_accepted_hit is not None):
    raise SystemExit("bounded context frontier or exact summary audit failed")

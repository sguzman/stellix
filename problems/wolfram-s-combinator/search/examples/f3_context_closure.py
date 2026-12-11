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
right_context_g_state = eval_g_term(right_one_hole_context)
left_context_g_state = eval_g_term(left_one_hole_context)
seed_g_state = eval_g_term(f3_seed_term)
if seed_g_state != 3:
    raise SystemExit(f"unexpected G state for f3Seed: {seed_g_state}")

def exclusion_op(left, right):
    return exclusion_rows[left][right]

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
print(f"f3_seed_g_state={seed_g_state}")
print("g_left_and_right_extensions_of_state3=[3]")
print(f"exclusion_pure_state_count={len(pure_exclusion_states)}")
print(f"exclusion_one_hole_context_state_count={len(context_exclusion_states)}")
print(f"exclusion_one_hole_context_product_states={sorted(context_product_projection)}")
print(f"exclusion_one_hole_context_accepting_state_count={len(context_g_accepted)}")
print(f"base_callback_source_state={source_state}")
print(f"base_callback_destination_state={destination_state}")
print("base_callback_states_in_f3_core=False")
print(f"b06_increment_states_i1_m0_empty={growth_states}")
print(f"b06_counter_reentry_states_two_zero_stack={counter_states}")
print(f"b06_counter_to_growth_states_minimal_zero={composite_states}")
print("b06_sample_terms_are_pure_s=True")

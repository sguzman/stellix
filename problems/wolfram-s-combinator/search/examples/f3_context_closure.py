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

# The constructive lane's base mixed-callback step, with frameLevel 0 and
# empty outer/remaining stacks, is an S/app-only term pair. This direct syntax
# embedding into Foundation.Template needs no hole interpretation.
def app(left, right):
    return (left, right)

def eval_term(term):
    if term == "s":
        return s
    return op(eval_term(term[0]), eval_term(term[1]))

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

print(f"f3_table_shape={len(rows)}x{len(rows[0])}")
print(f"f3_seed_state={seed_state}")
print(f"pure_states={sorted(pure)}")
print(f"pure_context_states={sorted(contexts)}")
print(f"f3_core_states={sorted(core)}")
print(f"context_states_in_core={sorted(contexts & core)}")
print(f"context_states_outside_core={sorted(contexts - core)}")
print(f"base_callback_source_state={source_state}")
print(f"base_callback_destination_state={destination_state}")
print("base_callback_states_in_f3_core=False")

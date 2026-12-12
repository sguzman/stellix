"""Exact finite audit of pure contexts around F3-core/G-rejected templates.

This checks a finite algebraic closure claim; it does not enumerate rewrites.
Run under the negative-lane 128 MiB / 5 CPU-second cap.
"""

from pathlib import Path
import re


SOURCE = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = SOURCE.read_text()


def read_rows(name, size):
    match = re.search(r"def " + name + r"\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
    if match is None:
        raise SystemExit(f"could not find {name}")
    rows = [
        [int(value) for value in re.findall(r"\d+", row)]
        for row in re.findall(r"#\[([^\]]*)\]", match.group(1))
    ]
    if len(rows) != size or any(len(row) != size for row in rows):
        raise SystemExit(f"unexpected {name} shape")
    return rows


def read_vector(name, size):
    match = re.search(r"def " + name + r"\b.*?:=\s*#\[(.*?)\]", source, re.S)
    if match is None:
        raise SystemExit(f"could not find {name}")
    values = [int(value) for value in re.findall(r"\d+", match.group(1))]
    if len(values) != size:
        raise SystemExit(f"unexpected {name} length")
    return values


def read_mask(name):
    match = re.search(r"^abbrev " + name + r"\b.*?\((\d+)\s*:\s*Nat\)", source, re.M)
    if match is None:
        raise SystemExit(f"could not find {name} mask")
    return int(match.group(1))


exclusion = read_rows("exclusionTable", 60)
f3 = read_rows("f3Table", 23)
g = read_rows("gTable", 26)
f_projection = read_vector("exclusionFProjection", 60)
g_projection = read_vector("exclusionGProjection", 60)
f_core = {q for q in range(23) if (1638400 >> q) & 1}
g_accept_mask = read_mask("gAccept")
if g_accept_mask != 67108855 or f_core != {16, 19, 20}:
    raise SystemExit("pinned core or acceptance mask changed")

# Confirm that the product table projects to the exact checked-in operations.
for x in range(60):
    for y in range(60):
        z = exclusion[x][y]
        if f_projection[z] != f3[f_projection[x]][f_projection[y]]:
            raise SystemExit("F3 product projection mismatch")
        if g_projection[z] != g[g_projection[x]][g_projection[y]]:
            raise SystemExit("G product projection mismatch")

# Every closed pure-S tree is generated from leaf state 0 by application.
pure = {0}
while True:
    larger = pure | {exclusion[x][y] for x in pure for y in pure}
    if larger == pure:
        break
    pure = larger

base = {
    state for state in range(60)
    if f_projection[state] in f_core
    and not ((g_accept_mask >> g_projection[state]) & 1)
}
context_closure = set(base)
while True:
    larger = context_closure | {
        exclusion[state][sibling]
        for state in context_closure for sibling in pure
    } | {
        exclusion[sibling][state]
        for state in context_closure for sibling in pure
    }
    if larger == context_closure:
        break
    context_closure = larger

projected_pairs = {
    (f_projection[state], g_projection[state]) for state in context_closure
}
escapes = sorted(
    (state, f_projection[state], g_projection[state])
    for state in context_closure
    if (g_accept_mask >> g_projection[state]) & 1
)
if base != {53, 56, 57}:
    raise SystemExit(f"unexpected core/reject base states: {sorted(base)}")
if context_closure != {3, 53, 56, 57}:
    raise SystemExit(f"unexpected pure-context closure: {sorted(context_closure)}")
if projected_pairs != {(3, 3), (16, 3), (19, 3), (20, 3)} or escapes:
    raise SystemExit("pure-context closure reaches a G-accepted state")

print(f"pure_product_states={len(pure)}")
print(f"core_rejected_base={sorted((s, f_projection[s], g_projection[s]) for s in base)}")
print(f"pure_context_closure={sorted((s, f_projection[s], g_projection[s]) for s in context_closure)}")
print(f"projected_pairs={sorted(projected_pairs)}")
print("g_accepting_escapes=[]")

"""Small exact unrestricted-rewrite probe for the context ((f3Seed S) S).

The search is intentionally bounded and is not a predecessor-language proof.
Run from the repository root with the documented 128 MiB / 5 CPU-second cap.
"""

from pathlib import Path
import re


SOURCE = Path(__file__).resolve().parents[2] / "Foundation.lean"
source_text = SOURCE.read_text()


def read_table(name, size):
    match = re.search(r"def " + name + r"\b.*?:=\s*#\[(.*?)\n\]", source_text, re.S)
    if match is None:
        raise SystemExit(f"could not locate checked-in {name}")
    rows = [
        [int(value) for value in re.findall(r"\d+", row)]
        for row in re.findall(r"#\[([^\]]*)\]", match.group(1))
    ]
    if len(rows) != size or any(len(row) != size for row in rows):
        raise SystemExit(f"unexpected {name} shape")
    return rows


f3_table = read_table("f3Table", 23)
table = read_table("gTable", 26)
accept_match = re.search(
    r"^abbrev gAccept\b.*?\((\d+)\s*:\s*Nat\)\.testBit", source_text, re.M
)
if accept_match is None or int(accept_match.group(1)) != 67108855:
    raise SystemExit("gAccept mask differs from the audited literal")
accept_mask = int(accept_match.group(1))

S = "S"


def app(left, right):
    return (left, right)


def evaluate(term):
    if term == S:
        return 0
    if term == "h":
        return 1
    return table[evaluate(term[0])][evaluate(term[1])]


def evaluate_f3(term):
    if term == S:
        return 0
    if term == "h":
        return 1
    return f3_table[evaluate_f3(term[0])][evaluate_f3(term[1])]


def leaves(term):
    if term in (S, "h"):
        return 1
    return leaves(term[0]) + leaves(term[1])


def root_contract(term):
    """Contract only a redex at this exact node (not an overapplied prefix)."""
    if term in (S, "h"):
        return None
    spine_args = []
    head = term
    while head not in (S, "h"):
        spine_args.append(head[1])
        head = head[0]
    if head != S or len(spine_args) != 3:
        return None
    c, b, a = spine_args
    return app(app(a, c), app(b, c))


def spine_arity(term):
    arity = 0
    head = term
    while head not in (S, "h"):
        arity += 1
        head = head[0]
    return arity if head == S else None


def outer_s_boundary_redex(term):
    """True when outer application to S creates a root redex."""
    return (
        term not in (S, "h")
        and term[1] == S
        and spine_arity(term[0]) == 2
    )


def successors(term):
    contracted = root_contract(term)
    if contracted is not None:
        yield contracted
    if term not in (S, "h"):
        for left in successors(term[0]):
            yield app(left, term[1])
        for right in successors(term[1]):
            yield app(term[0], right)


def format_term(term):
    if term == S:
        return "S"
    if term == "h":
        return "h"
    return f"({format_term(term[0])} {format_term(term[1])})"


# Reconstruct the exact Foundation.lean one-hole seed and append two S slots.
A = app(app(S, S), S)
P = app(app(S, A), S)
D = app(app(S, P), app(S, "h"))
seed = app(app(app(S, app(S, S)), S), D)
one_slot = app(seed, S)
start = app(one_slot, S)
if (evaluate_f3(start) != 3 or evaluate(one_slot) != 3
        or evaluate(start) != 3):
    raise SystemExit(
        f"source reconstruction mismatch: two-slot F3={evaluate_f3(start)}, "
        f"one-slot G={evaluate(one_slot)}, two-slot G={evaluate(start)}"
    )

MAX_DEPTH = 13
MAX_TERMS = 800
MAX_LEAVES = 256
frontier = {start}
seen = {start}
depth_counts = [len(frontier)]
boundary_redex_counts = [sum(outer_s_boundary_redex(t) for t in frontier)]
largest = leaves(start)
hit = None
hit_depth = None
truncated = False
truncate_reason = None

if (accept_mask >> evaluate(start)) & 1:
    hit, hit_depth = start, 0

for depth in range(1, MAX_DEPTH + 1):
    next_frontier = set()
    for term in sorted(frontier, key=format_term):
        for target in successors(term):
            size = leaves(target)
            largest = max(largest, size)
            if size > MAX_LEAVES:
                truncated = True
                truncate_reason = "leaf_cap"
                continue
            if target in seen or target in next_frontier:
                continue
            if len(seen) >= MAX_TERMS:
                truncated = True
                truncate_reason = "term_cap"
                break
            next_frontier.add(target)
            seen.add(target)
            if (accept_mask >> evaluate(target)) & 1:
                hit, hit_depth = target, depth
                break
        if hit is not None or truncated:
            break
    if hit is not None or truncated:
        break
    frontier = next_frontier
    depth_counts.append(len(frontier))
    boundary_redex_counts.append(sum(outer_s_boundary_redex(t) for t in frontier))

print(f"source_g_state={evaluate(start)}")
print(f"source_f3_state={evaluate_f3(start)}")
print(f"source_leaves={leaves(start)}")
print(f"depth_cap={MAX_DEPTH}")
print(f"term_cap={MAX_TERMS}")
print(f"leaf_cap={MAX_LEAVES}")
print(f"processed_depth_counts={depth_counts}")
print(f"outer_s_boundary_root_redex_counts={boundary_redex_counts}")
print(f"complete_radius={len(depth_counts) - 1}")
print(f"complete_radius_unique_terms={sum(depth_counts)}")
print(f"unique_terms_seen={len(seen)}")
print(f"largest_generated_term_leaves={largest}")
print(f"accepted_hit={hit is not None}")
print(f"accepted_hit_depth={hit_depth}")
if hit is not None:
    print(f"accepted_hit_g_state={evaluate(hit)}")
    print(f"accepted_hit_term={format_term(hit)}")
print(f"search_truncated={truncated}")
print(f"truncate_reason={truncate_reason}")

expected_depth_counts = [1, 1, 1, 2, 3, 6, 13, 30, 71, 169, 395]
if (depth_counts != expected_depth_counts
        or any(boundary_redex_counts)
        or hit is not None
        or truncate_reason != "term_cap"
        or sum(depth_counts) != 692):
    raise SystemExit("bounded radius-10 frontier or boundary audit changed")

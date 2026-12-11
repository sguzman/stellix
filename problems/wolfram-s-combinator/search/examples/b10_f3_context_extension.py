"""Small exact unrestricted-rewrite probe for the context ((f3Seed S) S).

The search is intentionally bounded and is not a predecessor-language proof.
Run from the repository root with the documented 128 MiB / 5 CPU-second cap.
"""

from pathlib import Path
import argparse
import re


SOURCE = Path(__file__).resolve().parents[2] / "Foundation.lean"
source_text = SOURCE.read_text()
parser = argparse.ArgumentParser()
parser.add_argument("--slots", type=int, default=2,
                    help="number of outer S arguments after f3Seed (minimum 1)")
args = parser.parse_args()
if args.slots < 1:
    raise SystemExit("--slots must be at least 1")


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


# Reconstruct the exact Foundation.lean one-hole seed and append S slots.
A = app(app(S, S), S)
P = app(app(S, A), S)
D = app(app(S, P), app(S, "h"))
seed = app(app(app(S, app(S, S)), S), D)
one_slot = app(seed, S)
start = one_slot
for _ in range(1, args.slots):
    start = app(start, S)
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
layers = [set(frontier)]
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
    layers.append(set(frontier))
    depth_counts.append(len(frontier))
    boundary_redex_counts.append(sum(outer_s_boundary_redex(t) for t in frontier))

print(f"source_g_state={evaluate(start)}")
print(f"source_f3_state={evaluate_f3(start)}")
print(f"outer_s_slots={args.slots}")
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

if args.slots == 2:
    expected_depth_counts = [1, 1, 1, 2, 3, 6, 13, 30, 71, 169, 395]
    if (depth_counts != expected_depth_counts
            or any(boundary_redex_counts)
            or hit is not None
            or truncate_reason != "term_cap"
            or sum(depth_counts) != 692):
        raise SystemExit("bounded radius-10 frontier or boundary audit changed")

if args.slots == 3:
    # Compare with the two-slot source by erasing one trailing S. This is a
    # finite graph-isomorphism check only; the exact boundary condition is
    # tested on every source state before comparing one-step edges.
    baseline_start = app(one_slot, S)
    baseline_frontier = {baseline_start}
    baseline_seen = {baseline_start}
    baseline_layers = [set(baseline_frontier)]
    for _depth in range(1, 11):
        baseline_next = set()
        for term in sorted(baseline_frontier, key=format_term):
            for target in successors(term):
                if leaves(target) > MAX_LEAVES:
                    raise SystemExit("baseline leaf cap reached before radius 10")
                if target in baseline_seen:
                    continue
                baseline_seen.add(target)
                if len(baseline_seen) > MAX_TERMS:
                    raise SystemExit("baseline term cap reached before radius 10")
                baseline_next.add(target)
        baseline_frontier = baseline_next
        baseline_layers.append(set(baseline_frontier))

    if len(layers) < 11 or len(baseline_layers) != 11:
        raise SystemExit("incomplete radius-10 layers for suffix comparison")
    if any(any(outer_s_boundary_redex(t) for t in layer)
           for layer in layers[:11]):
        raise SystemExit("outer-s boundary redex occurred within complete ball")
    for depth in range(11):
        projected = {term[0] for term in layers[depth]
                     if isinstance(term, tuple) and term[1] == S}
        if len(projected) != len(layers[depth]) or projected != baseline_layers[depth]:
            raise SystemExit(f"suffix projection layer mismatch at depth {depth}")
    edge_checks = 0
    for layer in layers[:10]:
        for term in layer:
            actual = set()
            for target in successors(term):
                if not isinstance(target, tuple) or target[1] != S:
                    raise SystemExit("a rewrite consumed the appended outer S")
                actual.add(target[0])
            expected = set(successors(term[0]))
            if actual != expected:
                raise SystemExit("suffix projection failed to preserve one-step edges")
            edge_checks += 1
    print("radius10_suffix_projection_layers_equal=True")
    print(f"suffix_projection_source_terms_checked={sum(map(len, layers[:10]))}")
    print(f"suffix_projection_one_step_edge_sets_checked={edge_checks}")

# Stream the complete outgoing edge layer from radius 10 without retaining a
# larger breadth-first frontier. This keeps the memory ceiling independent of
# the number of distinct radius-11 targets.
streamed_edges = 0
streamed_boundary_targets = 0
streamed_target_g_states = set()
streamed_target_f3_states = set()
streamed_accepted_witness = None
streamed_leaf_cap_hits = 0
streamed_table_checked_targets = 0
streamed_max_leaves = 0
for term in layers[10]:
    targets = set(successors(term))
    if args.slots == 3:
        if term[1] != S:
            raise SystemExit("outer suffix disappeared before streamed radius 11")
        projected_targets = set()
        for target in targets:
            if not isinstance(target, tuple) or target[1] != S:
                raise SystemExit("streamed edge consumed the outer suffix")
            projected_targets.add(target[0])
        if projected_targets != set(successors(term[0])):
            raise SystemExit("streamed radius-10 edge projection mismatch")
    streamed_edges += len(targets)
    for target in targets:
        target_leaves = leaves(target)
        streamed_max_leaves = max(streamed_max_leaves, target_leaves)
        if target_leaves > MAX_LEAVES:
            streamed_leaf_cap_hits += 1
            continue
        streamed_table_checked_targets += 1
        if outer_s_boundary_redex(target):
            streamed_boundary_targets += 1
        target_state = evaluate(target)
        target_f3_state = evaluate_f3(target)
        streamed_target_g_states.add(target_state)
        streamed_target_f3_states.add(target_f3_state)
        if (accept_mask >> target_state) & 1:
            streamed_accepted_witness = (term, target)

print(f"radius10_source_terms_streamed={len(layers[10])}")
print(f"radius10_outgoing_distinct_edges={streamed_edges}")
print(f"radius11_target_g_states={sorted(streamed_target_g_states)}")
print(f"radius11_target_f3_states={sorted(streamed_target_f3_states)}")
print(f"radius11_under_cap_table_checked_targets={streamed_table_checked_targets}")
print(f"radius11_under_cap_outer_s_boundary_targets={streamed_boundary_targets}")
print(f"radius11_leaf_cap_target_count={streamed_leaf_cap_hits}")
print(f"radius11_max_generated_leaves={streamed_max_leaves}")
print(f"radius11_accepted_target={streamed_accepted_witness is not None}")
if streamed_accepted_witness is not None:
    print(f"radius11_accepted_source={format_term(streamed_accepted_witness[0])}")
    print(f"radius11_accepted_term={format_term(streamed_accepted_witness[1])}")

if args.slots in (2, 3) and (
        streamed_edges != 2072
        or streamed_leaf_cap_hits != 7
        or streamed_table_checked_targets != 2065
        or streamed_target_g_states != {3}
        or streamed_target_f3_states != {3}
        or streamed_boundary_targets != 0
        or streamed_accepted_witness is not None):
    raise SystemExit("radius-10/11 streamed successor audit changed")
if args.slots == 3 and edge_checks != 297:
    raise SystemExit("two-to-three-slot radius-10 layer audit changed")

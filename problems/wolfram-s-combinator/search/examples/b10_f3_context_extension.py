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
    args = root_redex_args(term)
    if args is None:
        return None
    a, b, c = args
    return app(app(a, c), app(b, c))


def root_redex_args(term):
    """Return (a,b,c) iff term itself is exactly ((S a) b) c."""
    if term in (S, "h"):
        return None
    spine_args = []
    head = term
    while head not in (S, "h"):
        spine_args.append(head[1])
        head = head[0]
    if head != S or len(spine_args) != 3:
        return None
    return tuple(reversed(spine_args))


def redex_addresses(term, path=()):
    if root_redex_args(term) is not None:
        yield path
    if term not in (S, "h"):
        yield from redex_addresses(term[0], path + ("L",))
        yield from redex_addresses(term[1], path + ("R",))


def successors_with_addresses(term, path=()):
    args = root_redex_args(term)
    if args is not None:
        a, b, c = args
        yield path, app(app(a, c), app(b, c))
    if term not in (S, "h"):
        for address, target in successors_with_addresses(term[0], path + ("L",)):
            yield address, app(target, term[1])
        for address, target in successors_with_addresses(term[1], path + ("R",)):
            yield address, app(term[0], target)


def step_table_profile(term, address):
    """Exact (F3 state, G state, leaf count) after this contextual step.

    This computes the table image by folding the sibling context around the
    local contractum; it never constructs the reduct tree.
    """
    node = term
    frames = []
    for side in address:
        if side == "L":
            frames.append((side, node[1]))
            node = node[0]
        else:
            frames.append((side, node[0]))
            node = node[1]
    args = root_redex_args(node)
    if args is None:
        raise ValueError("address does not point to an exact S redex")
    a, b, c = args
    fa, fb, fc = evaluate_f3(a), evaluate_f3(b), evaluate_f3(c)
    ga, gb, gc = evaluate(a), evaluate(b), evaluate(c)
    f_state = f3_table[f3_table[fa][fc]][f3_table[fb][fc]]
    g_state = table[table[ga][gc]][table[gb][gc]]
    for side, sibling in reversed(frames):
        sf, sg = evaluate_f3(sibling), evaluate(sibling)
        if side == "L":
            f_state, g_state = f3_table[f_state][sf], table[g_state][sg]
        else:
            f_state, g_state = f3_table[sf][f_state], table[sg][g_state]
    return f_state, g_state, leaves(term) + leaves(c) - 1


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
        f"source reconstruction mismatch: F3={evaluate_f3(start)}, "
        f"one-slot G={evaluate(one_slot)}, {args.slots}-slot G={evaluate(start)}"
    )

MAX_DEPTH = 10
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
        for address, target in successors_with_addresses(term):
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

if args.slots in (2, 3):
    expected_depth_counts = [1, 1, 1, 2, 3, 6, 13, 30, 71, 169, 395]
    if (depth_counts != expected_depth_counts
            or any(boundary_redex_counts)
            or hit is not None
            or truncated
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

# Audit the non-materializing successor-state recurrence against explicit
# reducts on the smaller complete layers.
explicit_profile_checks = 0
for layer in layers[:10]:
    for term in layer:
        addressed_targets = list(successors_with_addresses(term))
        if {address for address, _ in addressed_targets} != set(redex_addresses(term)):
            raise SystemExit("addressed successor enumeration missed a redex")
        for address, target in addressed_targets:
            if leaves(target) > MAX_LEAVES:
                raise SystemExit("explicit recurrence audit exceeded leaf cap")
            exact = (evaluate_f3(target), evaluate(target), leaves(target))
            abstract = step_table_profile(term, address)
            if abstract != exact:
                raise SystemExit("context-fold successor profile mismatch")
            explicit_profile_checks += 1

# Every radius-10 redex is summarized by its exact target F3/G state and leaf
# count. The target tree itself is never constructed, including for results
# whose leaf count exceeds MAX_LEAVES.
target_f3_states = set()
target_g_states = set()
target_leaf_counts = []
radius10_redex_count = 0
accepted_profile = None
suffix_profile_checks = 0
for term in layers[10]:
    addresses = list(redex_addresses(term))
    radius10_redex_count += len(addresses)
    for address in addresses:
        profile = step_table_profile(term, address)
        f_state, g_state, target_leaves = profile
        target_f3_states.add(f_state)
        target_g_states.add(g_state)
        target_leaf_counts.append(target_leaves)
        if (accept_mask >> g_state) & 1:
            accepted_profile = (term, address, profile)

    if args.slots == 3:
        if term[1] != S:
            raise SystemExit("outer S disappeared before radius-10 transition")
        base_term = term[0]
        base_addresses = list(redex_addresses(base_term))
        expected_addresses = {("L",) + address for address in base_addresses}
        if set(addresses) != expected_addresses:
            raise SystemExit("two-to-three-slot redex-address map failed")
        for base_address in base_addresses:
            base_profile = step_table_profile(base_term, base_address)
            extended_profile = step_table_profile(term, ("L",) + base_address)
            expected_pair = (
                f3_table[base_profile[0]][0],
                table[base_profile[1]][0],
            )
            if extended_profile[:2] != expected_pair:
                raise SystemExit("two-to-three-slot table profile map failed")
            if extended_profile[2] != base_profile[2] + 1:
                raise SystemExit("two-to-three-slot leaf increment mismatch")
            suffix_profile_checks += 1

print(f"explicit_successor_profile_checks={explicit_profile_checks}")
print(f"radius10_source_terms={len(layers[10])}")
print(f"radius10_redex_occurrences={radius10_redex_count}")
print(f"radius11_target_f3_states={sorted(target_f3_states)}")
print(f"radius11_target_g_states={sorted(target_g_states)}")
print(f"radius11_target_leaf_range={(min(target_leaf_counts), max(target_leaf_counts)) if target_leaf_counts else None}")
print(f"radius11_g_accepted_profile={accepted_profile is not None}")
if accepted_profile is not None:
    term, address, profile = accepted_profile
    print(f"radius10_source_witness={format_term(term)}")
    print(f"radius10_redex_address={''.join(address) or 'root'}")
    print(f"radius11_target_profile={profile}")
print(f"two_to_three_slot_profile_checks={suffix_profile_checks}")

if args.slots in (2, 3) and (
        len(layers) != 11
        or truncated
        or depth_counts != [1, 1, 1, 2, 3, 6, 13, 30, 71, 169, 395]
        or sum(depth_counts) != 692
        or any(boundary_redex_counts)
        or explicit_profile_checks != 1338
        or radius10_redex_count != 2072
        or target_g_states != {3}
        or target_f3_states != {3}
        or accepted_profile is not None):
    raise SystemExit("radius-10/11 exact table audit changed")
if args.slots == 3 and (
        edge_checks != 297
        or suffix_profile_checks != 2072
        or target_leaf_counts and (min(target_leaf_counts), max(target_leaf_counts)) != (112, 289)):
    raise SystemExit("two-to-three-slot radius-10 projection audit changed")
if args.slots == 2 and target_leaf_counts and (
        (min(target_leaf_counts), max(target_leaf_counts)) != (111, 288)):
    raise SystemExit("two-slot radius-11 target-size audit changed")

"""Exact finite-state audits for the F3/G one-hole redex abstractions.

This combines the N-R165 address over-approximation with the checked-in
F3/G product automata, audits exact witness profiles, and builds a finite
strict-LO context relation. It avoids syntax enumeration and uses the
negative-lane resource cap.
"""

from collections import deque
from pathlib import Path
import re


FOUNDATION = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = FOUNDATION.read_text()


def read_rows(name, size):
    match = re.search(r"def " + name + r"\b.*?:=\s*#\[(.*?)\n\]", source, re.S)
    if match is None:
        raise SystemExit(f"could not locate {name}")
    rows = [
        [int(value) for value in re.findall(r"\d+", row)]
        for row in re.findall(r"#\[([^\]]*)\]", match.group(1))
    ]
    if len(rows) != size or any(len(row) != size for row in rows):
        raise SystemExit(f"unexpected {name} shape")
    return rows


def read_accept_mask():
    match = re.search(r"^abbrev gAccept\b.*?\((\d+)\s*:\s*Nat\)", source, re.M)
    if match is None:
        raise SystemExit("could not locate gAccept")
    return int(match.group(1))


f3 = read_rows("f3Table", 23)
g = read_rows("gTable", 26)
accept_mask = read_accept_mask()
if accept_mask != 67108855:
    raise SystemExit("gAccept mask differs from the pinned Foundation table")


def product_op(left, right):
    return f3[left[0]][right[0]], g[left[1]][right[1]]


S = "S"
H = "H"


def app(left, right):
    return left, right


def apply_suffix(term, suffix):
    for argument in suffix:
        term = app(term, argument)
    return term


def left_spine_arguments(term):
    arguments = []
    while isinstance(term, tuple):
        arguments.append(term[1])
        term = term[0]
    return term, tuple(reversed(arguments))


def leaf_count(term):
    if term in (S, H):
        return 1
    return leaf_count(term[0]) + leaf_count(term[1])


def hole_paths(term, prefix=""):
    if term == H:
        return (prefix,)
    if term == S:
        return ()
    return hole_paths(term[0], prefix + "L") + hole_paths(term[1], prefix + "R")


def root_redex_arguments(term):
    if not isinstance(term, tuple):
        return None
    left, third = term
    if not isinstance(left, tuple):
        return None
    left2, second = left
    if not isinstance(left2, tuple):
        return None
    head, first = left2
    if head != S:
        return None
    return first, second, third


def contract_root(term):
    parts = root_redex_arguments(term)
    if parts is None:
        raise ValueError("term is not a root redex")
    first, second, third = parts
    return app(app(first, third), app(second, third))


def contract_at(term, address):
    if not address:
        return contract_root(term)
    if not isinstance(term, tuple):
        raise ValueError("redex address runs past a leaf")
    if address[0] == "L":
        return app(contract_at(term[0], address[1:]), term[1])
    return app(term[0], contract_at(term[1], address[1:]))


def strict_lo_step(term, prefix=""):
    """Independent root/left/right selector for one native strict-LO step."""
    if root_redex_arguments(term) is not None:
        return prefix, contract_root(term)
    if not isinstance(term, tuple):
        return None
    left = strict_lo_step(term[0], prefix + "L")
    if left is not None:
        return left[0], app(left[1], term[1])
    right = strict_lo_step(term[1], prefix + "R")
    if right is not None:
        return right[0], app(term[0], right[1])
    return None


def redex_profiles(term, prefix=""):
    profiles = []
    parts = root_redex_arguments(term)
    if parts is not None:
        counts = tuple(len(hole_paths(arg)) for arg in parts)
        if sum(counts) == 1:
            slot = ("a", "b", "c")[counts.index(1)]
            profiles.append((prefix or "root", slot))
        elif sum(counts) == 0:
            profiles.append((prefix or "root", "off"))
    if isinstance(term, tuple):
        profiles.extend(redex_profiles(term[0], prefix + "L"))
        profiles.extend(redex_profiles(term[1], prefix + "R"))
    return profiles


def off_path_redex_order(redex_path, hole_path):
    common = 0
    while (common < len(redex_path) and common < len(hole_path)
           and redex_path[common] == hole_path[common]):
        common += 1
    if common == len(redex_path):
        return "ancestor"
    if common == len(hole_path):
        return "descendant"
    return "before" if redex_path[common] == "L" else "after"


def render(term):
    if term in (S, H):
        return term
    return f"({render(term[0])} {render(term[1])})"


# Exact joint states of closed pure-S terms: start at S and close under app.
closed = {(0, 0)}
while True:
    expanded = closed | {
        product_op(left, right) for left in closed for right in closed
    }
    if expanded == closed:
        break
    closed = expanded
if len(closed) != 37:
    raise SystemExit(f"unexpected closed product-state count: {len(closed)}")

# Retain one explicit pure-S witness for each reachable closed product state.
closed_witness = {(0, 0): S}
while True:
    additions = {}
    for left_state, left_term in tuple(closed_witness.items()):
        for right_state, right_term in tuple(closed_witness.items()):
            state = product_op(left_state, right_state)
            if state not in closed_witness and state not in additions:
                additions[state] = app(left_term, right_term)
    if not additions:
        break
    closed_witness.update(additions)
if set(closed_witness) != closed:
    raise SystemExit("closed-state witness construction is incomplete")

# Every one-hole template is generated from H by composing closed siblings.
one_hole_states = {(1, 1)}
while True:
    expanded = one_hole_states | {
        product_op(hole_state, closed_state)
        for hole_state in one_hole_states for closed_state in closed
    } | {
        product_op(closed_state, hole_state)
        for closed_state in closed for hole_state in one_hole_states
    }
    if expanded == one_hole_states:
        break
    one_hole_states = expanded
if len(one_hole_states) != 21:
    raise SystemExit(f"unexpected one-hole product-state count: {len(one_hole_states)}")

one_hole_witness = {(1, 1): H}
while True:
    additions = {}
    for hole_state, hole_term in tuple(one_hole_witness.items()):
        for closed_state, closed_term in tuple(closed_witness.items()):
            additions.setdefault(
                product_op(hole_state, closed_state), app(hole_term, closed_term)
            )
            additions.setdefault(
                product_op(closed_state, hole_state), app(closed_term, hole_term)
            )
    additions = {state: term for state, term in additions.items()
                 if state not in one_hole_witness}
    if not additions:
        break
    one_hole_witness.update(additions)
if set(one_hole_witness) != one_hole_states:
    raise SystemExit("one-hole product-state witnesses are incomplete")


def annotated_app(left, right):
    """Product state, hole count, S-spine, exact normality, and slot profile."""
    pair = product_op(left[:2], right[:2])
    holes = min(2, left[2] + right[2])
    head_s = left[3]
    # Cap at five to distinguish an exact four-slot shell from overapplication.
    spine = min(5, left[4] + 1) if head_s else 0
    slot_holes = (left[6] + (right[2],))[-4:] if head_s else ()
    root_redex = head_s and left[4] == 2
    normal = left[5] and right[5] and not root_redex
    return (*pair, holes, head_s, spine, normal, slot_holes)


S_ANNOTATION = (0, 0, 0, True, 0, True, ())
H_ANNOTATION = (1, 1, 1, False, 0, True, ())
closed_annotations = {S_ANNOTATION}
while True:
    expanded = closed_annotations | {
        annotated_app(left, right)
        for left in closed_annotations for right in closed_annotations
    }
    if expanded == closed_annotations:
        break
    closed_annotations = expanded
one_hole_annotations = {H_ANNOTATION}
while True:
    expanded = one_hole_annotations | {
        annotated_app(left, right)
        for left in one_hole_annotations for right in closed_annotations
    } | {
        annotated_app(left, right)
        for left in closed_annotations for right in one_hole_annotations
    }
    if expanded == one_hole_annotations:
        break
    one_hole_annotations = expanded
if (len(closed_annotations), len(one_hole_annotations)) != (54, 58):
    raise SystemExit(
        "unexpected normality/spine annotation closure: "
        f"{len(closed_annotations)}, {len(one_hole_annotations)}"
    )

# Retain one actual term for each bottom-up annotation. These witnesses let
# the slot-boundary audit check concrete strict-LO edges, not only table pairs.
closed_annotation_witness = {S_ANNOTATION: S}
while True:
    additions = {}
    for left, left_term in tuple(closed_annotation_witness.items()):
        for right, right_term in tuple(closed_annotation_witness.items()):
            annotation = annotated_app(left, right)
            if annotation not in closed_annotation_witness and annotation not in additions:
                additions[annotation] = app(left_term, right_term)
    if not additions:
        break
    closed_annotation_witness.update(additions)
if set(closed_annotation_witness) != closed_annotations:
    raise SystemExit("closed annotation witnesses are incomplete")

one_hole_annotation_witness = {H_ANNOTATION: H}
while True:
    additions = {}
    for hole_side, hole_term in tuple(one_hole_annotation_witness.items()):
        for closed_side, closed_term in tuple(closed_annotation_witness.items()):
            left_annotation = annotated_app(hole_side, closed_side)
            if left_annotation not in one_hole_annotation_witness and left_annotation not in additions:
                additions[left_annotation] = app(hole_term, closed_term)
            right_annotation = annotated_app(closed_side, hole_side)
            if right_annotation not in one_hole_annotation_witness and right_annotation not in additions:
                additions[right_annotation] = app(closed_term, hole_term)
    if not additions:
        break
    one_hole_annotation_witness.update(additions)
if set(one_hole_annotation_witness) != one_hole_annotations:
    raise SystemExit("one-hole annotation witnesses are incomplete")

# Exact strict-LO one-step relation on the one-hole carrier. Root events form
# the basis. The two context lifts are exactly LOStep.left/right: left lifts
# require only a non-redex root; right lifts also require a normal left sibling.
all_annotations = closed_annotations | one_hole_annotations


def is_protected_four_slot_shell(annotation):
    return (annotation[2] == 1 and annotation[3] and annotation[4] == 4
            and annotation[6] == (0, 0, 1, 0))


def old_lo_projection(annotation):
    # N-R173 capped spine arity at four; this projection preserves that table.
    return annotation[:4] + (min(4, annotation[4]), annotation[5])


projected_closed_annotations = {
    old_lo_projection(annotation) for annotation in closed_annotations
}
projected_one_hole_annotations = {
    old_lo_projection(annotation) for annotation in one_hole_annotations
}
if (len(projected_closed_annotations), len(projected_one_hole_annotations)) != (49, 33):
    raise SystemExit("shell refinement changed the N-R173 annotation projection")


protected_shell_annotations = {
    annotation for annotation in one_hole_annotations
    if is_protected_four_slot_shell(annotation)
}
root_edges = set()
for first in all_annotations:
    for second in all_annotations:
        for third in all_annotations:
            source = annotated_app(
                annotated_app(annotated_app(S_ANNOTATION, first), second), third
            )
            target = annotated_app(
                annotated_app(first, third), annotated_app(second, third)
            )
            if (source[2] <= 1 and target[2] == source[2]
                    and not source[5]):
                root_edges.add((source, target))
lo_edges = set(root_edges)
pending_edges = list(root_edges)
while pending_edges:
    source, target = pending_edges.pop()
    for sibling in all_annotations:
        if source[2] + sibling[2] > 1:
            continue
        # LOStep.left: source-root must not itself be a redex.
        if not (source[3] and source[4] == 2):
            lifted = (annotated_app(source, sibling),
                      annotated_app(target, sibling))
            if lifted not in lo_edges:
                lo_edges.add(lifted)
                pending_edges.append(lifted)
        # LOStep.right: left sibling is normal and the new root is not a redex.
        if (sibling[5] and not (sibling[3] and sibling[4] == 2)):
            lifted = (annotated_app(sibling, source),
                      annotated_app(sibling, target))
            if lifted not in lo_edges:
                lo_edges.add(lifted)
                pending_edges.append(lifted)
lo_targets_at_3_3 = {
    (target[0], target[1])
    for source, target in lo_edges
    if source[0:2] == (3, 3) and source[2] == target[2] == 1
}
if any(source[2] != target[2] for source, target in lo_edges):
    raise SystemExit("LO context closure changed the hole count")
projected_root_edges = {
    (old_lo_projection(source), old_lo_projection(target))
    for source, target in root_edges
}
projected_lo_edges = {
    (old_lo_projection(source), old_lo_projection(target))
    for source, target in lo_edges
}
protected_shell_edges = {
    (source, target) for source, target in lo_edges
    if is_protected_four_slot_shell(source)
}
expected_lo_targets_at_3_3 = {
    (3, 1), (3, 3), (3, 4), (3, 13), (3, 18), (3, 25),
    (16, 3), (19, 3), (20, 3),
}
if ((len(projected_root_edges), len(projected_lo_edges)) != (41, 109)
        or not protected_shell_annotations or protected_shell_edges
        or lo_targets_at_3_3 != expected_lo_targets_at_3_3):
    raise SystemExit(
        "unexpected strict-LO context relation: "
        f"projected=({len(projected_root_edges)}, {len(projected_lo_edges)}), "
        f"shell=({len(protected_shell_annotations)}, {len(protected_shell_edges)}), "
        f"targets={sorted(lo_targets_at_3_3)}"
    )

# Challenge the N-R162 protected-shell result against all other one-hole
# placements in the same exact four-argument S-headed grammar. The vector is
# ordered by the four left-spine arguments a,b,c,d in S a b c d.
four_slot_shell_summary = {}
four_slot_shell_witnesses = {}
for vector in ((1, 0, 0, 0), (0, 1, 0, 0),
               (0, 0, 1, 0), (0, 0, 0, 1)):
    shell = {
        annotation for annotation in one_hole_annotations
        if annotation[2] == 1 and annotation[3] and annotation[4] == 4
        and annotation[6] == vector
    }
    shell_edges = {
        (before, after) for before, after in lo_edges if before in shell
    }
    from_33 = {
        (after[0], after[1]) for before, after in shell_edges
        if before[:2] == (3, 3)
    }
    accepted_from_33 = {
        state for state in from_33 if (accept_mask >> state[1]) & 1
    }
    four_slot_shell_summary[vector] = (
        len(shell), len(shell_edges), tuple(sorted(from_33)),
        tuple(sorted(accepted_from_33)),
    )
    if vector == (0, 0, 1, 0):
        if from_33 or shell_edges:
            raise SystemExit("third-slot protected shell acquired a LO edge")
        continue
    if len([annotation for annotation in shell if annotation[:2] == (3, 3)]) != 1 or (3, 25) not in accepted_from_33:
        raise SystemExit(f"expected slot counterexample missing for {vector}")
expected_four_slot_shell_summary = {
    (1, 0, 0, 0): (1, 9, ((3, 3), (3, 25), (19, 3)), ((3, 25),)),
    (0, 1, 0, 0): (1, 4, ((3, 3), (3, 25)), ((3, 25),)),
    (0, 0, 1, 0): (2, 0, (), ()),
    (0, 0, 0, 1): (3, 10, ((3, 3), (3, 25)), ((3, 25),)),
}
if four_slot_shell_summary != expected_four_slot_shell_summary:
    raise SystemExit(f"unexpected four-slot shell table: {four_slot_shell_summary}")
four_slot_shell_product_states = {
    vector: tuple(sorted({annotation[:2] for annotation in one_hole_annotations
                          if annotation[2] == 1 and annotation[3]
                          and annotation[4] == 4 and annotation[6] == vector}))
    for vector in ((1, 0, 0, 0), (0, 1, 0, 0),
                   (0, 0, 1, 0), (0, 0, 0, 1))
}
expected_four_slot_shell_product_states = {
    (1, 0, 0, 0): ((3, 3),),
    (0, 1, 0, 0): ((3, 3),),
    (0, 0, 1, 0): ((3, 3), (19, 3)),
    (0, 0, 0, 1): ((3, 1), (3, 3), (3, 25)),
}
if four_slot_shell_product_states != expected_four_slot_shell_product_states:
    raise SystemExit(
        f"unexpected four-slot shell product states: {four_slot_shell_product_states}"
    )


def address_images(word):
    yield word
    for i in range(len(word) - 1):
        if word[i:i + 2] == "LR":
            yield word[:i] + "RL" + word[i + 2:]
    for i in range(len(word) - 2):
        if word[i:i + 3] == "LLR":
            yield word[:i] + "LL" + word[i + 3:]


def address_closure(word):
    reached = {word}
    pending = [word]
    while pending:
        current = pending.pop()
        for image in address_images(current):
            if image not in reached:
                reached.add(image)
                pending.append(image)
    return reached


def possible_product_states(address):
    # A hole starts at state (1,1). Build its ancestors from the inside out;
    # every sibling is an arbitrary closed pure-S term.
    states = {(1, 1)}
    for side in reversed(address):
        if side == "L":
            states = {product_op(hole_side, sibling)
                      for hole_side in states for sibling in closed}
        else:
            states = {product_op(sibling, hole_side)
                      for sibling in closed for hole_side in states}
    return states


def possible_product_witnesses(address):
    witnesses = {(1, 1): H}
    for side in reversed(address):
        updated = {}
        for hole_state, hole_term in witnesses.items():
            for sibling_state, sibling_term in closed_witness.items():
                if side == "L":
                    state = product_op(hole_state, sibling_state)
                    term = app(hole_term, sibling_term)
                else:
                    state = product_op(sibling_state, hole_state)
                    term = app(sibling_term, hole_term)
                updated.setdefault(state, term)
        witnesses = updated
    return witnesses


def eval_pair(term):
    if term == S:
        return 0, 0
    if term == H:
        return 1, 1
    return product_op(eval_pair(term[0]), eval_pair(term[1]))


def annotate_term(term):
    if term == S:
        return S_ANNOTATION
    if term == H:
        return H_ANNOTATION
    return annotated_app(annotate_term(term[0]), annotate_term(term[1]))


four_slot_shell_witnesses = {}
for slot_index, vector in ((0, (1, 0, 0, 0)), (1, (0, 1, 0, 0)),
                           (3, (0, 0, 0, 1))):
    hole_args = [one_hole_states if i == slot_index else closed
                 for i in range(4)]
    suffix_states = one_hole_states if slot_index == 3 else closed
    prefix_states = closed if slot_index == 3 else one_hole_states
    suffix_by_prefix_pair = {}
    for before in prefix_states:
        for after in prefix_states:
            for suffix in suffix_states:
                if (product_op(before, suffix) == (3, 3)
                        and product_op(after, suffix) == (3, 25)):
                    suffix_by_prefix_pair.setdefault((before, after), suffix)
    found = None
    for first in sorted(hole_args[0]):
        for second in sorted(hole_args[1]):
            for third in sorted(hole_args[2]):
                before = product_op(
                    product_op(product_op((0, 0), first), second), third
                )
                after = product_op(
                    product_op(first, third), product_op(second, third)
                )
                suffix = suffix_by_prefix_pair.get((before, after))
                if suffix is not None:
                    found = (first, second, third, suffix)
                    break
            if found is not None:
                break
        if found is not None:
            break
    if found is None:
        raise SystemExit(f"could not construct concrete slot witness for {vector}")
    argument_terms = [
        (one_hole_witness if i == slot_index else closed_witness)[state]
        for i, state in enumerate(found)
    ]
    witness = app(app(app(app(S, argument_terms[0]), argument_terms[1]),
                       argument_terms[2]), argument_terms[3])
    target = contract_at(witness, "L")
    lo_step = strict_lo_step(witness)
    source_annotation = annotate_term(witness)
    if (source_annotation[:2] != (3, 3) or source_annotation[2] != 1
            or not source_annotation[3] or source_annotation[4] != 4
            or source_annotation[6] != vector
            or root_redex_arguments(witness) is not None
            or not redex_profiles(witness)
            or redex_profiles(witness)[0][0] != "L"
            or lo_step != ("L", target)
            or eval_pair(target) != (3, 25)
            or len(hole_paths(target)) != 1
            or not ((accept_mask >> eval_pair(target)[1]) & 1)):
        raise SystemExit(f"concrete slot counterexample failed for {vector}")
    four_slot_shell_witnesses[vector] = (witness, target)

# Check the strict-LO activation boundary for any tested finite suffix length:
# the saturated prefix S a b c must win at address L^k, even with reducible
# closed payloads and reducible suffix arguments.
closed_redex = app(app(app(S, S), S), S)
one_hole_third = app(H, app(S, S))
lo_activation_checks = []
for suffix_length in range(9):
    suffix = [closed_redex if i % 2 == 0 else app(S, closed_redex)
              for i in range(suffix_length)]
    core = app(app(app(S, closed_redex), closed_redex), one_hole_third)
    source = apply_suffix(core, suffix)
    expected_address = "L" * suffix_length
    expected_target = apply_suffix(contract_root(core), suffix)
    selected = strict_lo_step(source)
    if (selected != (expected_address, expected_target)
            or len(hole_paths(source)) != 1
            or len(hole_paths(selected[1])) != 2):
        raise SystemExit(
            f"unexpected suffix activation at length {suffix_length}: {selected}"
        )
    lo_activation_checks.append((suffix_length, expected_address))

# Audit every unrestricted event address in one representative shell per
# suffix length. The unique cross-slot redex duplicates the c-hole; all other
# events are internal to an argument and preserve the slot vector.
unrestricted_shell_event_counts = []
one_hole_shell_event_counts = []
for suffix_length in range(9):
    suffix = [closed_redex if i % 2 == 0 else app(S, closed_redex)
              for i in range(suffix_length)]
    reducible_hole_slot = app(app(app(S, H), S), S)
    core = app(app(app(S, closed_redex), closed_redex), reducible_hole_slot)
    source = apply_suffix(core, suffix)
    shell_head, source_arguments = left_spine_arguments(source)
    expected_vector = (0, 0, 1) + (0,) * suffix_length
    if (shell_head != S or len(source_arguments) != suffix_length + 3
            or tuple(len(hole_paths(arg)) for arg in source_arguments)
            != expected_vector):
        raise SystemExit(f"source shell construction failed at suffix {suffix_length}")
    profiles = redex_profiles(source)
    core_address = "L" * suffix_length
    core_profile = core_address or "root"
    if sum(address == core_profile for address, _ in profiles) != 1:
        raise SystemExit(f"expected unique cross-slot redex at suffix {suffix_length}")
    preserving = 0
    for profile_address, _ in profiles:
        address = "" if profile_address == "root" else profile_address
        target = contract_at(source, address)
        if profile_address == core_profile:
            if len(hole_paths(target)) != 2:
                raise SystemExit("core redex did not duplicate the c-hole")
            continue
        if len(hole_paths(target)) != 1:
            raise SystemExit(
                f"non-core event changed hole count at suffix {suffix_length}: {address}"
            )
        target_head, target_arguments = left_spine_arguments(target)
        target_vector = tuple(len(hole_paths(arg)) for arg in target_arguments)
        if (target_head != S or len(target_arguments) != suffix_length + 3
                or target_vector != expected_vector):
            raise SystemExit(
                f"non-core event changed shell at suffix {suffix_length}: {address}"
            )
        preserving += 1
    unrestricted_shell_event_counts.append((suffix_length, len(profiles)))
    one_hole_shell_event_counts.append((suffix_length, preserving))


f3_a = app(app(S, S), S)
f3_p = app(app(S, f3_a), S)
f3_d = app(app(S, f3_p), app(S, H))
f3_seed = app(app(app(S, app(S, S)), S), f3_d)
source_term = app(f3_seed, S)
source_state = eval_pair(source_term)
if source_state != (3, 3):
    raise SystemExit(f"unexpected source product state: {source_state}")

# Exact finite table for one-hole-preserving strict-LO root steps from state
# (3,3), refined by whether the hole lies in the first or second redex slot.
# Every root redex is LO by root priority; the third slot must be closed.
root_slot_summary = {}
for slot in ("a", "b"):
    state_triples = set()
    targets = set()
    accepted_triples = set()
    for first in (one_hole_states if slot == "a" else closed):
        for second in (one_hole_states if slot == "b" else closed):
            for third in closed:
                before = product_op(
                    product_op(product_op((0, 0), first), second), third
                )
                if before != source_state:
                    continue
                triple = (first, second, third)
                target = product_op(
                    product_op(first, third), product_op(second, third)
                )
                state_triples.add(triple)
                targets.add(target)
                if (accept_mask >> target[1]) & 1:
                    accepted_triples.add(triple)
    root_slot_summary[slot] = (
        len(state_triples), len(accepted_triples), tuple(sorted(targets))
    )
expected_root_slot_summary = {
    "a": (28749, 1369, ((3, 3), (3, 25), (19, 3))),
    "b": (28293, 1631, ((3, 1), (3, 3), (3, 25), (16, 3))),
}
if root_slot_summary != expected_root_slot_summary:
    raise SystemExit(f"unexpected root-slot table: {root_slot_summary}")

source_address = "LRRR"
addresses = sorted(address_closure(source_address))
if addresses != ["LRRR", "RLRR", "RRLR", "RRRL"]:
    raise SystemExit(f"unexpected address closure: {addresses}")

by_address = {word: possible_product_states(word) for word in addresses}
state_counts = {word: len(states) for word, states in by_address.items()}
expected_state_counts = {"LRRR": 4, "RLRR": 6, "RRLR": 11, "RRRL": 1}
if state_counts != expected_state_counts:
    raise SystemExit(f"unexpected address product-state counts: {state_counts}")
compatible = {
    word: sorted(
        pair for pair in states
        if pair[0] == source_state[0]
        and (accept_mask >> pair[1]) & 1
    )
    for word, states in by_address.items()
}
expected_compatible = {
    "LRRR": [(3, 1), (3, 25)],
    "RLRR": [(3, 1), (3, 4), (3, 25)],
    "RRLR": [(3, 1), (3, 4), (3, 13), (3, 18), (3, 25)],
    "RRRL": [],
}
if compatible != expected_compatible:
    raise SystemExit(f"unexpected accepted product states: {compatible}")

# Refine the same necessary screen for both exact N-R190 one-hole factors.
# For each address in the position-only closure, compute the exact product
# states of all one-hole templates at that address. These are not path
# witnesses: the address closure forgets redex heads and sibling syntax.
n190_factor_address_profiles = {}
for label, initial_address in (
        ("second-slot", "LLRRR"), ("third-slot", "LRRRR")):
    profiles = []
    for address in sorted(address_closure(initial_address)):
        accepted = tuple(sorted(
            pair for pair in possible_product_states(address)
            if pair[0] == source_state[0]
            and (accept_mask >> pair[1]) & 1
        ))
        if accepted:
            profiles.append((address, accepted))
    n190_factor_address_profiles[label] = tuple(profiles)
expected_n190_factor_address_profiles = {
    "second-slot": (
        ("LLR", ((3, 25),)),
        ("LLRR", ((3, 25),)),
        ("LLRRR", ((3, 25),)),
        ("LRLR", ((3, 1), (3, 25))),
        ("LRLRR", ((3, 1), (3, 25))),
        ("LRRLR", ((3, 1), (3, 25))),
        ("RLLR", ((3, 1), (3, 4), (3, 25))),
        ("RLLRR", ((3, 1), (3, 4), (3, 25))),
        ("RLRLR", ((3, 1), (3, 4), (3, 25))),
        ("RRLLR", ((3, 1), (3, 4), (3, 13), (3, 18), (3, 25))),
    ),
    "third-slot": (
        ("LRRRR", ((3, 1), (3, 25))),
        ("RLRRR", ((3, 1), (3, 4), (3, 25))),
        ("RRLRR", ((3, 1), (3, 4), (3, 13), (3, 18), (3, 25))),
        ("RRRLR", ((3, 1), (3, 4), (3, 13), (3, 18), (3, 25))),
    ),
}
if n190_factor_address_profiles != expected_n190_factor_address_profiles:
    raise SystemExit(
        f"unexpected N-R190 address/product-state profiles: "
        f"{n190_factor_address_profiles}"
    )

# Check whether the abstract LRRR -> RLRR swap has actual root-event witnesses
# at the joint source state, with the hole in the second redex argument.
hole_in_second_argument = possible_product_states("RR")
hole_in_second_witnesses = possible_product_witnesses("RR")
root_event_cases = 0
root_event_targets = set()
root_event_witness = None
for first in sorted(closed):
    for second in sorted(hole_in_second_argument):
        for third in sorted(closed):
            before = product_op(product_op(product_op((0, 0), first), second), third)
            if before != source_state:
                continue
            root_event_cases += 1
            after = product_op(
                product_op(first, third), product_op(second, third)
            )
            if after[0] == source_state[0] and (accept_mask >> after[1]) & 1:
                root_event_targets.add(after)
                if root_event_witness is None:
                    first_term = closed_witness[first]
                    second_term = hole_in_second_witnesses[second]
                    third_term = closed_witness[third]
                    source_witness = app(app(app(S, first_term), second_term), third_term)
                    target_witness = app(
                        app(first_term, third_term), app(second_term, third_term)
                    )
                    if (eval_pair(source_witness) != source_state
                            or eval_pair(target_witness) != after
                            or hole_paths(source_witness) != ("LRRR",)
                            or hole_paths(target_witness) != ("RLRR",)
                            or leaf_count(source_witness) > leaf_count(target_witness)):
                        raise SystemExit("root-event witness failed direct checks")
                    root_event_witness = (after, source_witness, target_witness)

if (root_event_cases != 14826
        or root_event_targets != {(3, 1), (3, 25)}
        or root_event_witness is None):
    raise SystemExit(f"unexpected address-constrained root events: {root_event_targets}")

# Exhibit one concrete abstractly compatible template, without claiming it is
# reachable from the source term.
candidate_address = "LRRR"
candidate_state = (3, 25)
candidate = possible_product_witnesses(candidate_address)[candidate_state]
if (eval_pair(candidate) != candidate_state
        or hole_paths(candidate) != (candidate_address,)
        or hole_paths(source_term) != (source_address,)
        or leaf_count(candidate) != leaf_count(source_term)
        or candidate == source_term
        or not ((accept_mask >> candidate_state[1]) & 1)):
    raise SystemExit("candidate witness does not pass state/leaf checks")

seed_redex_profiles = redex_profiles(source_term)
seed_lo_target = contract_at(source_term, "L")
seed_lo_target_holes = hole_paths(seed_lo_target)


def erase_holes(term):
    if term in (S, H):
        return S
    return app(erase_holes(term[0]), erase_holes(term[1]))


def single_hole_projections(term, prefix=""):
    if term == H:
        return [(prefix, H)]
    if term == S:
        return []
    return (
        [(path, app(projection, erase_holes(term[1])))
         for path, projection in single_hole_projections(term[0], prefix + "L")]
        + [(path, app(erase_holes(term[0]), projection))
           for path, projection in single_hole_projections(term[1], prefix + "R")]
    )


def has_unsafe_hole(term):
    """Mirror Foundation.Unsafe for a one-hole term."""
    if term in (S, H):
        return False
    return (term[0] == H or has_unsafe_hole(term[0])
            or has_unsafe_hole(term[1]))


# N-R190's third right projection has a non-LO inner redex in its second
# argument. Contracting it duplicates the unique hole in the redex's third
# argument, giving a distinct occurrence-projection recurrence from N-R210's
# outer strict-LO step.
third_factor_right = app(
    app(app(S, app(S, erase_holes(f3_d))),
        app(erase_holes(f3_d), app(S, f3_d))),
    S,
)
third_factor_inner_profiles = redex_profiles(third_factor_right)
third_factor_inner_contractum = contract_at(third_factor_right, "LR")
third_factor_inner_projections = single_hole_projections(
    third_factor_inner_contractum
)
third_factor_inner_projection_summary = tuple(
    (path, eval_pair(term), has_unsafe_hole(term))
    for path, term in third_factor_inner_projections
)
third_factor_inner_lo_summary = []
for path, term in third_factor_inner_projections:
    selected = strict_lo_step(term)
    if selected is None:
        raise SystemExit(f"inner projection has no strict-LO step: {path}")
    next_projections = single_hole_projections(selected[1])
    third_factor_inner_lo_summary.append((
        path,
        selected[0],
        eval_pair(selected[1]),
        len(hole_paths(selected[1])),
        tuple((next_path, eval_pair(next_term), has_unsafe_hole(next_term))
              for next_path, next_term in next_projections),
    ))
third_factor_inner_lo_summary = tuple(third_factor_inner_lo_summary)
third_factor_inner_one_step_outcomes = []
for origin_path, term in third_factor_inner_projections:
    for address, slot in redex_profiles(term):
        redex_address = "" if address == "root" else address
        successor = contract_at(term, redex_address)
        successor_projections = single_hole_projections(successor)
        projection_summary = tuple(
            (path, eval_pair(projected), has_unsafe_hole(projected),
             bool((accept_mask >> eval_pair(projected)[1]) & 1))
            for path, projected in successor_projections
        )
        third_factor_inner_one_step_outcomes.append((
            origin_path,
            address,
            slot,
            projection_summary,
            bool(projection_summary)
            and all(accepted for _, _, _, accepted in projection_summary),
            any(unsafe for _, _, unsafe, _ in projection_summary),
        ))
third_factor_inner_one_step_outcomes = tuple(third_factor_inner_one_step_outcomes)
expected_third_factor_inner_one_step_outcomes = (
    ("LRLRRRR", "root", "b",
     (("RLLRRRR", (3, 3), False, False),), False, False),
    ("LRLRRRR", "LRL", "c",
     (("LRLLRRRR", (3, 3), False, False),
      ("LRLRRRRR", (3, 3), False, False)), False, False),
    ("LRRRRRR", "root", "b",
     (("RLRRRRR", (3, 3), False, False),), False, False),
    ("LRRRRRR", "LRL", "off",
     (("LRRRRRR", (3, 3), False, False),), False, False),
)
if ("LR", "c") not in third_factor_inner_profiles:
    raise SystemExit(
        f"expected inner third-slot redex missing: {third_factor_inner_profiles}"
    )
expected_third_factor_inner_projection_summary = (
    ("LRLRRRR", (3, 3), False),
    ("LRRRRRR", (3, 3), False),
)
expected_third_factor_inner_lo_summary = (
    ("LRLRRRR", "", (3, 3), 1, (("RLLRRRR", (3, 3), False),)),
    ("LRRRRRR", "", (3, 3), 1, (("RLRRRRR", (3, 3), False),)),
)
if (strict_lo_step(third_factor_right)[0] != ""
        or len(hole_paths(third_factor_inner_contractum)) != 2
        or third_factor_inner_projection_summary
        != expected_third_factor_inner_projection_summary
        or third_factor_inner_lo_summary != expected_third_factor_inner_lo_summary
        or third_factor_inner_one_step_outcomes
        != expected_third_factor_inner_one_step_outcomes):
    raise SystemExit(
        "unexpected non-LO third-factor split: "
        f"contractum_holes={len(hole_paths(third_factor_inner_contractum))} "
        f"projections={third_factor_inner_projection_summary} "
        f"LO={third_factor_inner_lo_summary}"
    )

third_factor_depth_two_positive_witnesses = []
third_factor_depth_two_unsafe_events = []
third_factor_depth_two_terminal_states = []
for origin_path, origin_term in third_factor_inner_projections:
    for first_address, first_slot in redex_profiles(origin_term):
        after_first = contract_at(
            origin_term, "" if first_address == "root" else first_address
        )
        first_projections = single_hole_projections(after_first)
        child_witnesses = []
        every_child_has_direct_witness = bool(first_projections)
        for child_path, child_term in first_projections:
            witnesses = []
            for second_address, second_slot in redex_profiles(child_term):
                after_second = contract_at(
                    child_term,
                    "" if second_address == "root" else second_address,
                )
                terminal_projections = single_hole_projections(after_second)
                terminal_summary = tuple(
                    (terminal_path, eval_pair(projected),
                     has_unsafe_hole(projected),
                     bool((accept_mask >> eval_pair(projected)[1]) & 1))
                    for terminal_path, projected in terminal_projections
                )
                third_factor_depth_two_terminal_states.extend(
                    state for _, state, _, _ in terminal_summary
                )
                if any(unsafe for _, _, unsafe, _ in terminal_summary):
                    third_factor_depth_two_unsafe_events.append(
                        (origin_path, first_address, child_path,
                         second_address, terminal_summary)
                    )
                if (terminal_summary and
                        all(accepted for _, _, _, accepted in terminal_summary)):
                    witnesses.append((second_address, second_slot,
                                      terminal_summary))
            if not witnesses:
                every_child_has_direct_witness = False
            child_witnesses.append((child_path, tuple(witnesses)))
        if every_child_has_direct_witness:
            third_factor_depth_two_positive_witnesses.append(
                (origin_path, first_address, first_slot, tuple(child_witnesses))
            )
third_factor_depth_two_summary = (
    tuple(third_factor_depth_two_positive_witnesses),
    tuple(third_factor_depth_two_unsafe_events),
    tuple(sorted(set(third_factor_depth_two_terminal_states))),
)
expected_third_factor_depth_two_summary = (
    (),
    (),
    ((3, 3), (3, 25)),
)
if third_factor_depth_two_summary != expected_third_factor_depth_two_summary:
    raise SystemExit(
        "unexpected two-step third-factor projection census: "
        f"{third_factor_depth_two_summary}"
    )

# N-R224 extends the same exact recurrence through five contraction levels. A
# positive result is a finite proof tree: at each one-hole node, one redex is
# chosen and every occurrence projection must itself reach G. Separately keep
# the complete all-redex projection closure to detect any Unsafe node through
# depth five. These remain bounded results, not a negative Pre*(G) proof.
def bounded_projection_predecessor_witness(term, remaining, memo, calls):
    key = (term, remaining)
    if key in memo:
        return memo[key]
    calls[0] += 1
    if calls[0] > 4096:
        raise SystemExit("depth-five predecessor proof tree exceeded 4096 calls")
    if bool((accept_mask >> eval_pair(term)[1]) & 1):
        memo[key] = ("G", eval_pair(term)[1])
        return memo[key]
    if has_unsafe_hole(term) or remaining == 0:
        memo[key] = None
        return None
    for address, slot in redex_profiles(term):
        successor = contract_at(term, "" if address == "root" else address)
        children = single_hole_projections(successor)
        if not children:
            continue
        child_witnesses = tuple(
            bounded_projection_predecessor_witness(child, remaining - 1,
                                                   memo, calls)
            for _, child in children
        )
        if all(witness is not None for witness in child_witnesses):
            memo[key] = (address, slot, child_witnesses)
            return memo[key]
    memo[key] = None
    return None


third_factor_depth_five_roots = tuple(
    (path, term) for path, term in third_factor_inner_projections
)
third_factor_depth_five_memo = {}
third_factor_depth_five_calls = [0]
third_factor_depth_five_witnesses = tuple(
    (path, bounded_projection_predecessor_witness(
        term, 5, third_factor_depth_five_memo,
        third_factor_depth_five_calls))
    for path, term in third_factor_depth_five_roots
)

third_factor_depth_five_levels = []
third_factor_depth_five_frontier = {
    term for _, term in third_factor_depth_five_roots
}
third_factor_depth_five_unsafe = []
third_factor_depth_five_state_image = []
for depth in range(6):
    for term in third_factor_depth_five_frontier:
        state = eval_pair(term)
        third_factor_depth_five_state_image.append((depth, state))
        if has_unsafe_hole(term):
            third_factor_depth_five_unsafe.append(
                (depth, state, render(term))
            )
    third_factor_depth_five_levels.append((
        depth,
        len(third_factor_depth_five_frontier),
        tuple(sorted({eval_pair(term) for term in
                      third_factor_depth_five_frontier})),
    ))
    if depth == 5:
        break
    next_frontier = set()
    for term in third_factor_depth_five_frontier:
        for address, _ in redex_profiles(term):
            successor = contract_at(term, "" if address == "root" else address)
            next_frontier.update(
                projected for _, projected in
                single_hole_projections(successor)
            )
    if len(next_frontier) > 2048:
        raise SystemExit("depth-five projection closure exceeded 2048 terms")
    if next_frontier and max(leaf_count(term) for term in next_frontier) > 4096:
        raise SystemExit("depth-five projection closure exceeded 4096 leaves")
    third_factor_depth_five_frontier = next_frontier

third_factor_depth_five_summary = (
    third_factor_depth_five_witnesses,
    tuple(sorted(set(third_factor_depth_five_unsafe))),
    tuple(third_factor_depth_five_levels),
    tuple(sorted(set(state for _, state in
                     third_factor_depth_five_state_image))),
    third_factor_depth_five_calls[0],
)
if len(third_factor_depth_five_witnesses) != 2:
    raise SystemExit("unexpected number of depth-five predecessor roots")
expected_third_factor_depth_five_summary = (
    (("LRLRRRR", None), ("LRRRRRR", None)),
    (),
    ((0, 2, ((3, 3),)), (1, 5, ((3, 3),)),
     (2, 11, ((3, 3), (3, 25))),
     (3, 31, ((3, 3), (3, 25))),
     (4, 98, ((3, 3), (3, 25))),
     (5, 313, ((3, 3), (3, 25)))),
    ((3, 3), (3, 25)),
    394,
)
if third_factor_depth_five_summary != expected_third_factor_depth_five_summary:
    raise SystemExit(
        "unexpected depth-five projection census: "
        f"{third_factor_depth_five_summary}"
    )


def subterm_at(term, address):
    for direction in address:
        if not isinstance(term, tuple):
            raise ValueError("redex address runs past a leaf")
        term = term[0] if direction == "L" else term[1]
    return term


seed_projections = single_hole_projections(seed_lo_target)
seed_projection_states = [(path, eval_pair(term)) for path, term in seed_projections]
if (seed_projection_states != [("LLRRR", (3, 3)), ("LRRRR", (3, 3))]
        or any((accept_mask >> state[1]) & 1 for _, state in seed_projection_states)):
    raise SystemExit(f"unexpected seed projection states: {seed_projection_states}")

seed_projection_lo = []
for path, term in seed_projections:
    step = strict_lo_step(term)
    if step is None:
        raise SystemExit(f"seed projection unexpectedly normal: {path}")
    address, target = step
    seed_projection_lo.append(
        (path, address, eval_pair(target), hole_paths(target))
    )
expected_projection_lo = [
    ("LLRRR", "L", (3, 3), ("LRLRR",)),
    ("LRRRR", "L", (3, 3), ("LLRRRR", "LRRRRR")),
]
if seed_projection_lo != expected_projection_lo:
    raise SystemExit(f"unexpected seed projection LO successors: {seed_projection_lo}")

seed_projection_lo32 = []
for path, term in seed_projections:
    states = []
    for _ in range(32):
        step = strict_lo_step(term)
        if step is None:
            raise SystemExit(f"seed projection normalized within 32 steps: {path}")
        _, term = step
        state = eval_pair(term)
        states.append(state)
        if state != (3, 3) or leaf_count(term) > 4096:
            raise SystemExit(f"seed projection LO32 guard/state failed: {path}")
    seed_projection_lo32.append(
        (path, len(states), len(hole_paths(term)), leaf_count(term),
         all(state == (3, 3) for state in states))
    )
expected_projection_lo32 = [
    ("LLRRR", 32, 6, 938, True),
    ("LRRRR", 32, 88, 938, True),
]
if seed_projection_lo32 != expected_projection_lo32:
    raise SystemExit(f"unexpected seed projection LO32 summary: {seed_projection_lo32}")

# Search for a finite proof/refutation tree using the exact predecessor
# step-invariance and arbitrary-occurrence decomposition. This is deliberately
# a small proof search, not a reduction-cone enumeration.
projection_tree_calls = 0
projection_tree_memo = {}
projection_tree_normals = []
projection_tree_accepts = []
projection_tree_unsafe = []
projection_tree_dangerous_events = []
projection_tree_safety_edges = 0
projection_tree_slot_counts = {"off": 0, "a": 0, "b": 0, "c": 0}
projection_tree_capped = False


def projection_predecessor_search(term, origin_path, depth=0, history=()):
    global projection_tree_calls, projection_tree_capped, projection_tree_safety_edges
    key = (origin_path, term)
    if key in projection_tree_memo:
        return projection_tree_memo[key]
    projection_tree_calls += 1
    if (projection_tree_calls > 512 or depth > 40
            or leaf_count(term) > 4096):
        projection_tree_capped = True
        return None

    state = eval_pair(term)
    if (accept_mask >> state[1]) & 1:
        if has_unsafe_hole(term):
            raise SystemExit("G-accepted projection is unsafe")
        projection_tree_accepts.append(
            (origin_path, history, state, hole_paths(term), leaf_count(term))
        )
        projection_tree_memo[key] = True
        return True

    if has_unsafe_hole(term):
        projection_tree_unsafe.append(
            (origin_path, history, state, hole_paths(term), leaf_count(term))
        )
        # By b10_g_predecessor_permanently_protected, this node cannot be in B.
        projection_tree_memo[key] = False
        return False

    step = strict_lo_step(term)
    if step is None:
        projection_tree_normals.append(
            (origin_path, history, state, hole_paths(term), leaf_count(term))
        )
        projection_tree_memo[key] = False
        return False

    address, successor = step
    if leaf_count(successor) > 4096:
        projection_tree_capped = True
        return None
    selected_redex = root_redex_arguments(subterm_at(term, address))
    if selected_redex is None:
        raise SystemExit("strict-LO selector returned a non-redex address")
    hole_slots = [index for index, argument in enumerate(selected_redex)
                  if hole_paths(argument)]
    if len(hole_slots) > 1:
        raise SystemExit("one-hole projection has multiple hole-bearing redex slots")
    slot = ("a", "b", "c")[hole_slots[0]] if hole_slots else "off"
    projection_tree_slot_counts[slot] += 1
    dangerous = selected_redex[0] == H or selected_redex[1] == H
    unsafe_successor = has_unsafe_hole(successor)
    if dangerous != unsafe_successor:
        raise SystemExit(
            "safe one-hole step violated the first-unsafe-event criterion"
        )
    projection_tree_safety_edges += 1
    if dangerous:
        projection_tree_dangerous_events.append(
            (origin_path, history, address,
             ("a" if selected_redex[0] == H else "b"),
             hole_paths(term), hole_paths(successor))
        )
    children = single_hole_projections(successor)
    expected_children = 2 if slot == "c" else 1
    if len(children) != expected_children:
        raise SystemExit(
            f"unexpected occurrence-projection branching for slot {slot}"
        )
    if not children:
        projection_tree_memo[key] = True
        return True

    child_results = []
    for child_path, child in children:
        child_results.append(projection_predecessor_search(
            child, origin_path, depth + 1,
            history + ((address, child_path),),
        ))
        if child_results[-1] is False:
            projection_tree_memo[key] = False
            return False
    if all(result is True for result in child_results):
        projection_tree_memo[key] = True
        return True
    projection_tree_memo[key] = None
    return None


projection_tree_results = [
    (path, projection_predecessor_search(term, path))
    for path, term in seed_projections
]
if (projection_tree_results != [("LLRRR", None), ("LRRRR", None)]
        or not projection_tree_capped or projection_tree_normals
        or len(projection_tree_accepts) != 74 or projection_tree_unsafe
        or projection_tree_dangerous_events
        or projection_tree_slot_counts != {"off": 196, "a": 36,
                                            "b": 51, "c": 125}):
    raise SystemExit(
        "unexpected bounded predecessor projection search: "
        f"results={projection_tree_results}, cap={projection_tree_capped}, "
        f"normal={len(projection_tree_normals)}, "
        f"accepted={len(projection_tree_accepts)}"
    )

root_witness_profiles = redex_profiles(root_event_witness[1])
root_target_profiles = redex_profiles(root_event_witness[2])
if (seed_redex_profiles != [("L", "c")]
        or len(seed_lo_target_holes) != 2):
    raise SystemExit(f"unexpected exact-seed redex profile: {seed_redex_profiles}")
if (root_witness_profiles != [("root", "b"), ("LRLL", "off")]
        or root_redex_arguments(root_event_witness[1]) is None):
    raise SystemExit(f"unexpected root-witness redex profiles: {root_witness_profiles}")
if root_target_profiles != [("RLLL", "off")]:
    raise SystemExit(f"unexpected root-witness target redex profiles: {root_target_profiles}")

# Reuse the existing N-R025 Pre*(G) pair to test whether merely distinguishing
# hole-bearing redexes from closed-subtree redexes is enough. Both terms have
# only an off-path redex; its LO order relative to the hole differs.
n_r025_d = app(S, app(app(S, S), S))
n_r025_q = app(app(app(S, S), S), n_r025_d)
n_r025_a = app(H, n_r025_q)
n_r025_b = app(app(n_r025_q, S), H)
n_r025_a_holes = hole_paths(n_r025_a)
n_r025_b_holes = hole_paths(n_r025_b)
n_r025_a_profiles = redex_profiles(n_r025_a)
n_r025_b_profiles = redex_profiles(n_r025_b)
if (eval_pair(n_r025_a) != (3, 3) or eval_pair(n_r025_b) != (3, 3)
        or n_r025_a_holes != ("L",) or n_r025_b_holes != ("R",)
        or n_r025_a_profiles != [("R", "off")]
        or n_r025_b_profiles != [("LL", "off")]
        or off_path_redex_order(n_r025_a_profiles[0][0], n_r025_a_holes[0]) != "after"
        or off_path_redex_order(n_r025_b_profiles[0][0], n_r025_b_holes[0]) != "before"):
    raise SystemExit("N-R025 relative redex-order witness changed")
n_r025_a1 = contract_at(n_r025_a, "R")
n_r025_b1 = contract_at(n_r025_b, "LL")
n_r025_b2 = contract_at(n_r025_b1, "L")
if (redex_profiles(n_r025_a1) or eval_pair(n_r025_a1) != (3, 3)
        or redex_profiles(n_r025_b1) != [("L", "off")]
        or eval_pair(n_r025_b1) != (3, 3)
        or redex_profiles(n_r025_b2) != [("L", "off")]
        or eval_pair(n_r025_b2) != (3, 25)
        or not ((accept_mask >> eval_pair(n_r025_b2)[1]) & 1)):
    raise SystemExit("N-R025 leftmost-outermost path witness changed")
known_lo_edges = (
    (n_r025_a, n_r025_a1), (n_r025_b, n_r025_b1),
    (n_r025_b1, n_r025_b2),
    (root_event_witness[1], root_event_witness[2]),
)
if any((annotate_term(before), annotate_term(after)) not in lo_edges
       for before, after in known_lo_edges):
    raise SystemExit("known concrete LO edge missing from context relation")
seed_annotation = annotate_term(source_term)
n_r025_b_annotation = annotate_term(n_r025_b)
if (old_lo_projection(seed_annotation) != old_lo_projection(n_r025_b_annotation)
        or seed_annotation == n_r025_b_annotation):
    raise SystemExit("expected seed/N-R025 summary collision disappeared")
old_one_hole_edges = {}
for before, after in projected_lo_edges:
    if before[2] == after[2] == 1:
        old_one_hole_edges.setdefault(before, set()).add(after)
old_seed_annotation = old_lo_projection(seed_annotation)
old_abstract_seed_reach = {old_seed_annotation}
old_abstract_seed_queue = deque([old_seed_annotation])
while old_abstract_seed_queue:
    current = old_abstract_seed_queue.popleft()
    for target in old_one_hole_edges.get(current, ()):
        if target not in old_abstract_seed_reach:
            old_abstract_seed_reach.add(target)
            old_abstract_seed_queue.append(target)
old_abstract_seed_accepting = {
    state[:2] for state in old_abstract_seed_reach
    if (accept_mask >> state[1]) & 1
}
refined_one_hole_edges = {}
for before, after in lo_edges:
    if before[2] == after[2] == 1:
        refined_one_hole_edges.setdefault(before, set()).add(after)
refined_seed_reach = {seed_annotation}
refined_seed_queue = deque([seed_annotation])
while refined_seed_queue:
    current = refined_seed_queue.popleft()
    for target in refined_one_hole_edges.get(current, ()):
        if target not in refined_seed_reach:
            refined_seed_reach.add(target)
            refined_seed_queue.append(target)
refined_seed_accepting = {
    state[:2] for state in refined_seed_reach
    if (accept_mask >> state[1]) & 1
}
if (len(old_abstract_seed_reach) != 19
        or old_lo_projection(annotate_term(n_r025_b2)) not in old_abstract_seed_reach
        or eval_pair(n_r025_b2) not in old_abstract_seed_accepting
        or len(refined_seed_reach) != 1 or refined_seed_accepting
        or is_protected_four_slot_shell(seed_annotation) is False):
    raise SystemExit("unexpected abstract seed closure or N-R025 false positive")

print(f"closed_joint_states={len(closed)}")
print(f"one_hole_joint_states={len(one_hole_states)}")
print(f"root_slot_transitions_from_3_3={root_slot_summary}")
print(f"normal_spine_annotations=({len(closed_annotations)}, {len(one_hole_annotations)})")
print(f"n_r173_projected_annotations=({len(projected_closed_annotations)}, {len(projected_one_hole_annotations)})")
print(f"strict_lo_shell_refined_annotations=({len(closed_annotations)}, {len(one_hole_annotations)})")
print(f"strict_lo_abstract_edges=(root={len(root_edges)}, lifted={len(lo_edges)})")
print(f"strict_lo_projected_edges=(root={len(projected_root_edges)}, lifted={len(projected_lo_edges)})")
print(f"protected_shell_annotations={len(protected_shell_annotations)} shell_edges={len(protected_shell_edges)}")
print(f"four_slot_shell_summary={four_slot_shell_summary}")
print(f"four_slot_shell_product_states={four_slot_shell_product_states}")
print(f"strict_lo_targets_from_onehole_3_3={sorted(lo_targets_at_3_3)}")
print(f"source_state={source_state}")
print(f"address_closure={addresses}")
print(f"product_state_counts={state_counts}")
print(f"same_f3_and_G_accepted_states={compatible}")
print(f"n190_factor_address_profiles={n190_factor_address_profiles}")
print(f"hole_in_second_argument_product_states={len(hole_in_second_argument)}")
print(f"root_event_state_triples_at_3_3={root_event_cases}")
print(f"root_event_accepted_targets_at_state_3_3={sorted(root_event_targets)}")
print(f"root_event_witness_target_state={root_event_witness[0]}")
print(f"root_event_witness_source={render(root_event_witness[1])}")
print(f"root_event_witness_target={render(root_event_witness[2])}")
print(f"root_event_witness_leaf_counts={leaf_count(root_event_witness[1]), leaf_count(root_event_witness[2])}")
print(f"seed_redex_profiles={seed_redex_profiles}")
print(f"seed_lo_target_state={eval_pair(seed_lo_target)} hole_count={len(seed_lo_target_holes)}")
print(f"seed_single_hole_projection_states={seed_projection_states} all_G_rejected=True")
print(f"seed_projection_LO_successors={seed_projection_lo}")
print(f"seed_projection_LO32={seed_projection_lo32}")
print(f"third_factor_inner_redex_profiles={third_factor_inner_profiles}")
print(f"third_factor_inner_projection_summary={third_factor_inner_projection_summary}")
print(f"third_factor_inner_lo_summary={third_factor_inner_lo_summary}")
print(f"third_factor_inner_one_step_outcomes={third_factor_inner_one_step_outcomes}")
print(f"third_factor_depth_two_summary={third_factor_depth_two_summary}")
print(f"third_factor_depth_five_summary={third_factor_depth_five_summary}")
print("seed_projection_predecessor_tree="
      f"results:{projection_tree_results} calls:{projection_tree_calls} "
      f"memo:{len(projection_tree_memo)} capped:{projection_tree_capped} "
      f"normal_rejected:{len(projection_tree_normals)} "
      f"G_hits:{len(projection_tree_accepts)} "
      f"unsafe_nodes:{len(projection_tree_unsafe)} "
      f"dangerous_events:{len(projection_tree_dangerous_events)} "
      f"safety_edges:{projection_tree_safety_edges} "
      f"slot_counts:{projection_tree_slot_counts} "
      f"first_unsafe:{projection_tree_unsafe[:1]}")
print(f"root_event_witness_redex_profiles={root_witness_profiles}")
print(f"root_event_witness_target_redex_profiles={root_target_profiles}")
print("root_event_witness_is_root_LO_redex=True")
print(f"n_r025_a_state={eval_pair(n_r025_a)} hole={n_r025_a_holes} redexes={n_r025_a_profiles} relative_order=after")
print(f"n_r025_b_state={eval_pair(n_r025_b)} hole={n_r025_b_holes} redexes={n_r025_b_profiles} relative_order=before")
print(f"n_r025_a_lo_successor_state={eval_pair(n_r025_a1)} target_redexes={redex_profiles(n_r025_a1)}")
print(f"n_r025_b_lo_trace_states={eval_pair(n_r025_b), eval_pair(n_r025_b1), eval_pair(n_r025_b2)}")
print(f"old_seed_annotation_collision={old_lo_projection(seed_annotation) == old_lo_projection(n_r025_b_annotation)}")
print(f"seed_annotation={seed_annotation}")
print(f"old_abstract_seed_reach_annotations={len(old_abstract_seed_reach)} accepting_states={sorted(old_abstract_seed_accepting)}")
print(f"shell_refined_seed_reach_annotations={len(refined_seed_reach)} accepting_states={sorted(refined_seed_accepting)}")
print(f"abstract_candidate_address={candidate_address}")
print(f"abstract_candidate_state={candidate_state}")
print(f"abstract_candidate_leaves={leaf_count(candidate)}")
print(f"abstract_candidate_term={render(candidate)}")
for vector, (before, after) in sorted(four_slot_shell_witnesses.items()):
    selected = strict_lo_step(before)
    print(f"four_slot_witness_{vector}=address:{selected[0]} "
          f"state:{eval_pair(before)}->{eval_pair(after)} "
          f"term:({render(before)} -> {render(after)})")
print(f"multi_suffix_LO_activation_checks={lo_activation_checks}")
print(f"unrestricted_shell_event_counts={unrestricted_shell_event_counts}")
print(f"one_hole_preserving_shell_events={one_hole_shell_event_counts}")
print("all assertions passed")

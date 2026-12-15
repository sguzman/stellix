from functools import lru_cache

S = "S"
H = "H"

@lru_cache(maxsize=None)
def terms(leaves, holes):
    if leaves == 1:
        if holes == 0:
            return frozenset((S,))
        if holes == 1:
            return frozenset((H,))
        return frozenset()
    out = set()
    for left_leaves in range(1, leaves):
        right_leaves = leaves - left_leaves
        for left_holes in range(holes + 1):
            right_holes = holes - left_holes
            for left in terms(left_leaves, left_holes):
                for right in terms(right_leaves, right_holes):
                    out.add((left, right))
    return frozenset(out)


def hole_paths(term, prefix=()):
    if term == H:
        return (prefix,)
    if term == S:
        return ()
    return hole_paths(term[0], prefix + (0,)) + hole_paths(term[1], prefix + (1,))


def hole_count(term):
    return len(hole_paths(term))


def is_right_spine_hole(term):
    paths = hole_paths(term)
    return len(paths) == 1 and all(side == 1 for side in paths[0])


def spine_args(term):
    args = []
    while isinstance(term, tuple):
        args.append(term[1])
        term = term[0]
    if term != S:
        return None
    return tuple(reversed(args))


def protected_shell_slots(term):
    args = spine_args(term)
    if args is None or len(args) != 4:
        return None
    if tuple(hole_count(arg) for arg in args) == (0, 0, 1, 0):
        return args
    return None


def root_contract(term):
    if (not isinstance(term, tuple) or not isinstance(term[0], tuple)
            or not isinstance(term[0][0], tuple) or term[0][0][0] != S):
        return None
    _, a = term[0][0]
    b = term[0][1]
    c = term[1]
    return ((a, c), (b, c))


def one_steps(term, address=()):
    root = root_contract(term)
    if root is not None:
        yield address, root
    if isinstance(term, tuple):
        for path, changed in one_steps(term[0], address + (0,)):
            yield path, (changed, term[1])
        for path, changed in one_steps(term[1], address + (1,)):
            yield path, (term[0], changed)


def render_path(path):
    return "".join("R" if side else "L" for side in path) or "root"


def hole_turn_counts(term):
    paths = hole_paths(term)
    assert len(paths) == 1
    path = paths[0]
    return path.count(0), path.count(1)


def address_word(term):
    return render_path(hole_paths(term)[0]) if hole_paths(term)[0] else ""


def address_abstract_images(word):
    yield word
    for index in range(len(word) - 1):
        if word[index:index + 2] == "LR":
            yield word[:index] + "RL" + word[index + 2:]
    for index in range(len(word) - 2):
        if word[index:index + 3] == "LLR":
            yield word[:index] + "LL" + word[index + 3:]


def left_turn_count(word):
    return word.count("L")


def leading_right_turn_count(word):
    return len(word.split("L", 1)[0])


def right_turns_after_each_left(word):
    out = []
    seen_left = 0
    for index, turn in enumerate(word):
        if turn == "L":
            seen_left += 1
            out.append(word[index + 1:].count("R"))
    return tuple(out)


def address_closure(word):
    reached = {word}
    pending = [word]
    while pending:
        current = pending.pop()
        for image in address_abstract_images(current):
            if image not in reached:
                reached.add(image)
                pending.append(image)
    return reached


all_one_hole_sources = 0
all_one_hole_steps = 0
all_one_hole_preserving_steps = 0
right_turn_decreases = 0
low_left_turn_sources = 0
low_left_turn_preserving_steps = 0
address_abstract_cases = {"fixed": 0, "swap": 0, "delete": 0}
for leaf_count in range(1, 9):
    for term in terms(leaf_count, 1):
        all_one_hole_sources += 1
        source_left_turns, source_right_turns = hole_turn_counts(term)
        if source_left_turns <= 1:
            low_left_turn_sources += 1
        for _, target_term in one_steps(term):
            all_one_hole_steps += 1
            if hole_count(target_term) != 1:
                continue
            all_one_hole_preserving_steps += 1
            target_left_turns, target_right_turns = hole_turn_counts(target_term)
            assert target_left_turns == source_left_turns, (term, target_term)
            assert source_right_turns - target_right_turns in (0, 1), (
                term, target_term
            )
            source_word = address_word(term)
            target_word = address_word(target_term)
            images = set(address_abstract_images(source_word))
            assert target_word in images, (source_word, target_word)
            if target_word == source_word:
                address_abstract_cases["fixed"] += 1
            elif source_word.count("R") == target_word.count("R"):
                address_abstract_cases["swap"] += 1
            else:
                address_abstract_cases["delete"] += 1
            assert left_turn_count(source_word) == left_turn_count(target_word)
            assert leading_right_turn_count(source_word) <= \
                leading_right_turn_count(target_word)
            source_suffix_counts = right_turns_after_each_left(source_word)
            target_suffix_counts = right_turns_after_each_left(target_word)
            assert len(source_suffix_counts) == len(target_suffix_counts)
            assert all(target <= source for source, target in zip(
                source_suffix_counts, target_suffix_counts
            )), (source_word, target_word)
            if target_right_turns < source_right_turns:
                right_turn_decreases += 1
            if source_left_turns <= 1:
                low_left_turn_preserving_steps += 1
                assert target_right_turns == source_right_turns, (
                    term, target_term
                )

right_spine_sources = 0
right_spine_steps = 0
right_spine_preserving_steps = 0
right_spine_changed_addresses = 0
for leaf_count in range(1, 9):
    for term in terms(leaf_count, 1):
        paths = hole_paths(term)
        assert len(paths) == 1
        if not all(side == 1 for side in paths[0]):
            continue
        right_spine_sources += 1
        for _, target in one_steps(term):
            right_spine_steps += 1
            target_paths = hole_paths(target)
            if len(target_paths) != 1:
                continue
            right_spine_preserving_steps += 1
            assert all(side == 1 for side in target_paths[0]), (term, target)
            if target_paths[0] != paths[0]:
                right_spine_changed_addresses += 1
assert right_spine_changed_addresses == 0

shell_sources = 0
shell_steps = 0
shell_preserving_steps = 0
for leaf_count in range(1, 9):
    for term in terms(leaf_count, 1):
        if protected_shell_slots(term) is None:
            continue
        shell_sources += 1
        for _, target in one_steps(term):
            shell_steps += 1
            if hole_count(target) != 1:
                continue
            shell_preserving_steps += 1
            assert protected_shell_slots(target) is not None, (term, target)

# Exact B10 source f3_seed_right_s = f3Seed applied to S.
f3_a = ((S, S), S)
f3_p = ((S, f3_a), S)
f3_d = ((S, f3_p), (S, H))
f3_seed = (((S, (S, S)), S), f3_d)
f3_seed_right_s = (f3_seed, S)
source_slots = protected_shell_slots(f3_seed_right_s)
assert source_slots is not None
assert hole_paths(f3_seed_right_s) == ((0, 1, 1, 1),)
source_steps = list(one_steps(f3_seed_right_s))
shell_contracts = [(path, target) for path, target in source_steps if render_path(path) == "L"]
assert len(shell_contracts) == 1
assert hole_count(shell_contracts[0][1]) == 2
source_preserving = [target for _, target in source_steps if hole_count(target) == 1]
assert all(protected_shell_slots(t) is not None for t in source_preserving)
assert len(source_steps) == 1 and len(source_preserving) == 0

# N-R153's accepted one-hole target has its hole in the fourth spine argument.
target = (
    ((((S, ((S, S), S)), S), ((S, S), S)),
     ((S, H), ((S, S), S)))
)
target_slots = spine_args(target)
assert hole_paths(target) == ((1, 0, 1),)
assert target_slots is not None and len(target_slots) == 4
assert tuple(hole_count(arg) for arg in target_slots) == (0, 0, 0, 1)
assert protected_shell_slots(target) is None
assert target != f3_seed_right_s
assert hole_turn_counts(f3_seed_right_s) == (1, 3)
assert hole_turn_counts(target) == (1, 2)

# The per-gap inequalities are necessary but not a complete address test.
gap_source = "LRLR"
gap_target = "LLR"
assert gap_source.count("L") == gap_target.count("L") == 2
assert gap_source.count("R") == 2 and gap_target.count("R") == 1
assert leading_right_turn_count(gap_source) <= leading_right_turn_count(gap_target)
assert all(target_count <= source_count for source_count, target_count in zip(
    right_turns_after_each_left(gap_source),
    right_turns_after_each_left(gap_target),
))
assert gap_target not in address_closure(gap_source)

print(f"all_one_hole_sources_leaves_1_to_8={all_one_hole_sources}")
print(f"all_one_hole_one_step_contractions={all_one_hole_steps}")
print(f"all_one_hole_preserving_contractions={all_one_hole_preserving_steps}")
print(f"one_hole_steps_decreasing_right_turn_count={right_turn_decreases}")
print(f"address_abstract_step_cases={address_abstract_cases}")
print(f"sources_with_at_most_one_left_turn={low_left_turn_sources}")
print(f"preserving_steps_from_those_sources={low_left_turn_preserving_steps}")
print(f"right_spine_sources_leaves_1_to_8={right_spine_sources}")
print(f"right_spine_one_step_contractions={right_spine_steps}")
print(f"right_spine_one_hole_preserving={right_spine_preserving_steps}")
print(f"right_spine_preserving_with_changed_hole_address={right_spine_changed_addresses}")
print(f"four_slot_shell_sources_leaves_1_to_8={shell_sources}")
print(f"four_slot_shell_one_step_contractions={shell_steps}")
print(f"four_slot_shell_one_hole_preserving={shell_preserving_steps}")
print(f"f3_seed_right_s_hole_address={render_path(hole_paths(f3_seed_right_s)[0])}")
print(f"f3_seed_right_s_one_step_contractions={len(source_steps)}")
print(f"f3_seed_right_s_one_hole_preserving={len(source_preserving)}")
print(f"f3_seed_right_s_only_redex_address={render_path(shell_contracts[0][0])}")
print(f"f3_seed_right_s_only_contractum_holes={hole_count(shell_contracts[0][1])}")
print(f"N_R153_target_hole_address={render_path(hole_paths(target)[0])}")
print(f"N_R153_target_slot_hole_counts={tuple(hole_count(arg) for arg in target_slots)}")
print(f"address_gap_counterexample={gap_source}->{gap_target}")
print(f"address_gap_counterexample_closure={sorted(address_closure(gap_source))}")
print("all assertions passed")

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


def is_right_spine_hole(term):
    paths = hole_paths(term)
    return len(paths) == 1 and all(side == 1 for side in paths[0])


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

checked_sources = 0
checked_steps = 0
preserving_steps = 0
same_address_steps = 0
first_bad = None
for leaf_count in range(1, 9):
    for term in terms(leaf_count, 1):
        paths = hole_paths(term)
        assert len(paths) == 1
        if not all(side == 1 for side in paths[0]):
            continue
        checked_sources += 1
        for address, target in one_steps(term):
            checked_steps += 1
            target_paths = hole_paths(target)
            if len(target_paths) != 1:
                continue
            preserving_steps += 1
            if not all(side == 1 for side in target_paths[0]):
                first_bad = (term, address, target, target_paths[0])
                break
            if target_paths[0] != paths[0]:
                same_address_steps += 1
        if first_bad is not None:
            break
    if first_bad is not None:
        break

assert first_bad is None, first_bad
assert same_address_steps == 0

# N-R153's one-hole accepted target has path RLR, unlike f3Seed's RRR.
target = (
    ((((S, ((S, S), S)), S), ((S, S), S)),
     ((S, H), ((S, S), S)))
)
assert hole_paths(target) == ((1, 0, 1),)
assert not is_right_spine_hole(target)

print(f"right_spine_sources_leaves_1_to_8={checked_sources}")
print(f"one_step_contractions_checked={checked_steps}")
print(f"one_hole_preserving_contractions={preserving_steps}")
print(f"preserving_contractions_with_changed_hole_address={same_address_steps}")
print(f"N_R153_target_hole_address={render_path(hole_paths(target)[0])}")
print("all assertions passed")

"""Audit the first suffix-activation macro from the F3 seed, under hard caps."""

from pathlib import Path
import re


SOURCE = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = SOURCE.read_text()
match = re.search(r"def gTable.*?:= #\[(.*?)\n\]", source, re.S)
if match is None:
    raise SystemExit("could not find the pinned G table")
g = [
    [int(x) for x in re.findall(r"\d+", row)]
    for row in re.findall(r"#\[([^\]]*)\]", match.group(1))
]
if len(g) != 26 or any(len(row) != 26 for row in g):
    raise SystemExit("unexpected G table shape")
accept_match = re.search(
    r"^abbrev gAccept\b.*?\((\d+)\s*:\s*Nat\)\.testBit", source, re.M
)
if accept_match is None or int(accept_match.group(1)) != 67108855:
    raise SystemExit("pinned G acceptance mask changed")
if any(g[3][q] != 3 or g[q][3] != 3 for q in range(26)):
    raise SystemExit("G state 3 is no longer two-sided absorbing")

S = "S"
H = "h"


def app(left, right):
    return (left, right)


def g_eval(term):
    if term == S:
        return 0
    if term == H:
        return 1
    return g[g_eval(term[0])][g_eval(term[1])]


def root_args(term):
    args = []
    head = term
    while isinstance(head, tuple):
        args.append(head[1])
        head = head[0]
    if head != S or len(args) != 3:
        return None
    return tuple(reversed(args))


def contract(term):
    args = root_args(term)
    if args is None:
        return None
    x, y, z = args
    return app(app(x, z), app(y, z))


def lo_step(term, path=()):
    target = contract(term)
    if target is not None:
        return path, target
    if not isinstance(term, tuple):
        return None
    left = lo_step(term[0], path + ("L",))
    if left is not None:
        address, reduct = left
        return address, app(reduct, term[1])
    right = lo_step(term[1], path + ("R",))
    if right is not None:
        address, reduct = right
        return address, app(term[0], reduct)
    return None


# Exact definitions from Foundation.lean.
a = app(app(S, S), S)
p = app(app(S, a), S)
d = app(app(S, p), app(S, H))
seed = app(app(app(S, app(S, S)), S), d)
v1 = app(app(app(S, S), d), app(S, d))
v2 = app(app(S, app(S, d)), app(d, app(S, d)))
if contract(seed) != v1 or contract(v1) != v2:
    raise SystemExit("seed prefix equations differ from the source")
if (g_eval(seed), g_eval(v1), g_eval(v2)) != (3, 3, 3):
    raise SystemExit("an active-prefix boundary state changed")

# Continue through two guard-carrying contractions after the first boundary.
# Check the strict-LO addresses with two reducible suffix examples; the
# symbolic spine and finite-table arguments below are independent of r.
for suffix in (H, seed):
    current = app(seed, suffix)
    addresses = []
    for expected in (("L",), ("L",), (), (), ("L",), ("L", "L"), ("L", "L", "L")):
        found = lo_step(current)
        if found is None or found[0] != expected:
            actual = None if found is None else "".join(found[0]) or "root"
            raise SystemExit(
                f"unexpected LO address for suffix {suffix!r}: "
                f"expected {''.join(expected) or 'root'}, got {actual}"
            )
        addresses.append("".join(found[0]) or "root")
        current = found[1]
    z = app(app(d, app(S, d)), suffix)
    pz = app(app(a, z), app(S, z))
    shz = app(app(S, H), z)
    rz = app(suffix, z)
    w = app(app(S, z), app(S, z))
    expected_target = app(app(app(w, app(S, z)), shz), rz)
    if current != expected_target:
        raise SystemExit("seven-step LO target differs from the macro")

# At the boundary source v2 r, the redex arguments are S d, d (S d), r.
# The middle argument has G state 3, which is absorbing on both sides.
sd_state = g[0][g_eval(d)]
guard_state = g[g_eval(d)][sd_state]
if (g_eval(d), sd_state, guard_state) != (1, 4, 3):
    raise SystemExit("the pinned G guard states changed")
boundary_targets = []
sixth_states = []
for suffix_state in range(26):
    z_state = g[guard_state][suffix_state]
    first_branch = g[sd_state][suffix_state]
    second_branch = g[guard_state][suffix_state]
    target = g[first_branch][second_branch]
    boundary_targets.append(target)
    if target != 3:
        raise SystemExit(f"boundary accepts suffix state {suffix_state}: {target}")
    # At the next root step, and then inside the left d/p spine, the third
    # argument remains a context containing z, whose G state is 3.
    fourth = g[g[g_eval(d)][z_state]][g[suffix_state][z_state]]
    fifth = g[g[g_eval(p)][z_state]][g[g[0][1]][z_state]]
    sixth_left = g[
        g[g[g_eval(a)][z_state]][g[0][z_state]]
    ][g[g[0][1]][z_state]]
    sixth = g[sixth_left][g[suffix_state][z_state]]
    # The following redex is a z, with a= f3A = S S S; its
    # contractum is (S z)(S z), still carrying state 3.
    seventh_left = g[g[0][z_state]][g[0][z_state]]
    seventh = g[
        g[g[seventh_left][g[0][z_state]]][g[g[0][1]][z_state]]
    ][g[suffix_state][z_state]]
    sixth_states.append((sixth, seventh))
    if (z_state, fourth, fifth, sixth, seventh) != (3, 3, 3, 3, 3):
        raise SystemExit(f"G guard failed after boundary at suffix state {suffix_state}")

print("lo_addresses_for_reducible_suffixes=[L,L,root,root,L,LL,LLL]")
print(f"seed_guard_states=(G(D),G(S D),G(D (S D)))={(g_eval(d), sd_state, guard_state)}")
print("suffix_state_count=26")
print(f"boundary_target_states={sorted(set(boundary_targets))}")
print(f"steps6_7_target_states={sorted({q for pair in sixth_states for q in pair})}")

# Continue the same strict-LO orbit through contraction 18.  The marker Q
# stands for an arbitrary suffix.  At each step the selected redex is
# leftmost-outermost before every Q occurrence in preorder, so replacing Q
# by a reducible term cannot change these addresses.
Q = "Q"


def q_paths(term, path=()):
    if term == Q:
        yield path
    elif isinstance(term, tuple):
        yield from q_paths(term[0], path + ("L",))
        yield from q_paths(term[1], path + ("R",))


def precedes_holes(redex_path, holes):
    for hole_path in holes:
        for redex_side, hole_side in zip(redex_path, hole_path):
            if redex_side != hole_side:
                if redex_side != "L" or hole_side != "R":
                    return False
                break
        else:
            return len(redex_path) < len(hole_path)
    return True


def q_eval(term, q_state):
    if term == Q:
        return q_state
    if term == S:
        return 0
    if term == H:
        return 1
    return g[q_eval(term[0], q_state)][q_eval(term[1], q_state)]


long_addresses = None
for suffix_state in range(26):
    current = app(seed, Q)
    if q_eval(current, suffix_state) != 3:
        raise SystemExit(f"source G guard failed for suffix state {suffix_state}")
    addresses = []
    for step_index in range(18):
        found = lo_step(current)
        if found is None:
            raise SystemExit(f"parametric orbit normalized at step {step_index}")
        address, target = found
        if not precedes_holes(address, list(q_paths(current))):
            raise SystemExit(
                f"step {step_index + 1} may enter a reducible suffix at {address}"
            )
        if q_eval(target, suffix_state) != 3:
            raise SystemExit(
                f"G guard failed for suffix state {suffix_state} at step {step_index + 1}"
            )
        addresses.append("".join(address) or "root")
        current = target
    if long_addresses is None:
        long_addresses = addresses
    elif addresses != long_addresses:
        raise SystemExit(f"LO address sequence depends on suffix state {suffix_state}")

for suffix in (H, seed):
    current = app(seed, suffix)
    for step_index, expected in enumerate(long_addresses):
        found = lo_step(current)
        if found is None or ("".join(found[0]) or "root") != expected:
            actual = None if found is None else "".join(found[0]) or "root"
            raise SystemExit(
                f"sample suffix LO mismatch at step {step_index + 1}: {actual} != {expected}"
            )
        current = found[1]
        if g_eval(current) != 3:
            raise SystemExit(f"sample suffix G guard failed at step {step_index + 1}")

print(f"lo_addresses_through_step18={long_addresses}")
print("parametric_suffix_states=26; targets_through_step18=all_G_state_3")
print("reducible_suffix_samples=[h,f3Seed]; steps=18; addresses_and_states_match")

# Test whether the local G-state triple of a contracted redex determines the
# next such triple along one fixed LO orbit.
def term_at(term, address):
    for side in address:
        term = term[0] if side == "L" else term[1]
    return term


current = app(seed, H)
orbit_profiles = []
for step_index in range(30):
    found = lo_step(current)
    if found is None:
        raise SystemExit(f"profile orbit normalized at step {step_index}")
    address, target = found
    redex_args = root_args(term_at(current, address))
    if redex_args is None:
        raise SystemExit(f"LO target {step_index + 1} is not a root redex")
    profile = tuple(g_eval(arg) for arg in redex_args)
    if g_eval(current) != 3 or g_eval(target) != 3:
        raise SystemExit(f"orbit G state escaped 3 at step {step_index + 1}")
    orbit_profiles.append(("".join(address) or "root", profile))
    current = target

same_profile_early = orbit_profiles[16][1]
same_profile_late = orbit_profiles[28][1]
next_profile_early = orbit_profiles[17][1]
next_profile_late = orbit_profiles[29][1]
if not (same_profile_early == same_profile_late == (1, 4, 4)):
    raise SystemExit("expected repeated local profile was not found")
if next_profile_early != (4, 4, 4) or next_profile_late != (1, 4, 4):
    raise SystemExit("the repeated profile's distinct successors changed")

print(
    "same_redex_profile=(1,4,4); step17_next=(4,4,4); "
    "step29_next=(1,4,4)"
)
print("conclusion=local_G_triple_does_not_determine_next_LO_redex_triple")

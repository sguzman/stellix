"""Capped diagnostic: a two-layer G/spine summary still collides on f3Seed h."""

from functools import lru_cache
from pathlib import Path
import re

source = (Path(__file__).resolve().parents[2] / "Foundation.lean").read_text()
match = re.search(r"def gTable.*?:= #\[(.*?)\n\]", source, re.S)
if match is None:
    raise SystemExit("could not find pinned G table")
g = [
    [int(x) for x in re.findall(r"\d+", row)]
    for row in re.findall(r"#\[([^\]]*)\]", match.group(1))
]
if len(g) != 26 or any(len(row) != 26 for row in g):
    raise SystemExit("unexpected G table shape")

S, H = "S", "h"
Term = tuple


def app(a, b):
    return (a, b)


@lru_cache(None)
def g_eval(t):
    if t == S:
        return 0
    if t == H:
        return 1
    return g[g_eval(t[0])][g_eval(t[1])]


def redex_args(t):
    args = []
    head = t
    while isinstance(head, tuple):
        args.append(head[1])
        head = head[0]
    if head != S or len(args) != 3:
        return None
    return tuple(reversed(args))


def redexes(t, path=()):
    args = redex_args(t)
    if args is not None:
        yield path, args
    if isinstance(t, tuple):
        yield from redexes(t[0], path + (0,))
        yield from redexes(t[1], path + (1,))


def contract(args):
    x, y, z = args
    return app(app(x, z), app(y, z))


def replace(t, path, reduct):
    if not path:
        return reduct
    if path[0] == 0:
        return app(replace(t[0], path[1:], reduct), t[1])
    return app(t[0], replace(t[1], path[1:], reduct))


def one_step_reducts(t):
    return tuple(replace(t, p, contract(a)) for p, a in redexes(t))


def head_shape(t):
    args = []
    head = t
    while isinstance(head, tuple):
        args.append(head[1])
        head = head[0]
    args.reverse()
    if head != S:
        return ("other",)
    return ("S", min(3, len(args)), tuple(g_eval(x) for x in args[:3]))


@lru_cache(None)
def H1(t):
    """G state, root left-spine shape, and G states of all one-step reducts."""
    return (
        g_eval(t),
        head_shape(t),
        frozenset(g_eval(r) for r in one_step_reducts(t)),
    )


@lru_cache(None)
def H2(t):
    """H1 plus the set of H1 summaries of all one-step reducts."""
    return H1(t), frozenset(H1(r) for r in one_step_reducts(t))


a = app(app(S, S), S)
p = app(app(S, a), S)
d = app(app(S, p), app(S, H))
seed = app(app(app(S, app(S, S)), S), d)
term = app(seed, H)
profiles = []
addresses = []
for _ in range(24):
    choices = sorted(redexes(term), key=lambda item: item[0])
    if not choices:
        raise SystemExit("orbit ended before 24 contractions")
    path, args = choices[0]
    addresses.append("".join("L" if bit == 0 else "R" for bit in path) or "root")
    profiles.append(tuple(H2(x) for x in args))
    term = replace(term, path, contract(args))

# Continue the same fixed orbit to the 30-step horizon of N-R078.
for _ in range(6):
    choices = sorted(redexes(term), key=lambda item: item[0])
    if not choices:
        raise SystemExit("orbit ended before 30 contractions")
    path, args = choices[0]
    addresses.append("".join("L" if bit == 0 else "R" for bit in path) or "root")
    profiles.append(tuple(H2(x) for x in args))
    term = replace(term, path, contract(args))

collisions = [
    (i + 1, j + 1)
    for i in range(len(profiles) - 1)
    for j in range(i + 1, len(profiles) - 1)
    if profiles[i] == profiles[j] and profiles[i + 1] != profiles[j + 1]
]
if collisions != [(17, 23)]:
    raise SystemExit(f"unexpected H2 collision report: {collisions}")
if addresses[16] != "LLLLLLLL" or addresses[22] != "LLLLLLLLLLL":
    raise SystemExit("orbit addresses differ from the pinned 30-step audit")
if len(addresses) != 30:
    raise SystemExit("expected exactly 30 strict-LO contractions")
def address_depth(address):
    return 0 if address == "root" else len(address)


parity_collisions = [
    (i, j)
    for i, j in collisions
    if address_depth(addresses[i - 1]) % 2
    == address_depth(addresses[j - 1]) % 2
]
if parity_collisions:
    raise SystemExit(f"depth parity leaves transition ambiguity: {parity_collisions}")
profile_keys = profiles[:29]
decorated_keys = [
    (profiles[i], address_depth(addresses[i]) % 2) for i in range(29)
]
if (len(set(profile_keys)), len(set(decorated_keys))) != (25, 29):
    raise SystemExit("unexpected H2/depth-parity profile repetition counts")

# The simple G argument triples at the repeated H2 profiles agree, but their
# next contraction profiles differ. These compact values aid review without
# printing the recursive H2 objects.
def g_profile(step):
    t = app(seed, H)
    for _ in range(step - 1):
        path, args = sorted(redexes(t), key=lambda item: item[0])[0]
        t = replace(t, path, contract(args))
    return tuple(g_eval(x) for x in sorted(redexes(t), key=lambda item: item[0])[0][1])

print("strict_LO_steps=30")
print("H2_collision_contractions=(17,23)")
print("same_H2_profile=True; successor_H2_profiles_differ=True")
print("redex_depths_at_collision=8,11")
print("depth_parity_separates_only_divergent_collision=True")
print("unique_H2_profiles=25/29; unique_H2_plus_parity_profiles=29/29")
print(f"G_argument_profiles={g_profile(17)},{g_profile(23)}")
print(f"next_G_argument_profiles={g_profile(18)},{g_profile(24)}")
print(f"cached_H1={H1.cache_info().currsize}; cached_H2={H2.cache_info().currsize}")

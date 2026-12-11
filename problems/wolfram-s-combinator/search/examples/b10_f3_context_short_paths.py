"""Search small pure one-hole contexts of f3Seed for short accepted paths.

This is bounded witness search over context syntax and three rewrite steps,
not an unbounded predecessor-language result.
"""

from functools import lru_cache
from pathlib import Path
import re


FOUNDATION = Path(__file__).resolve().parents[2] / "Foundation.lean"
source = FOUNDATION.read_text()


def read_table(name, size):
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


f3 = read_table("f3Table", 23)
g = read_table("gTable", 26)
accept_match = re.search(
    r"^abbrev gAccept\b.*?\((\d+)\s*:\s*Nat\)\.testBit", source, re.M
)
if accept_match is None or int(accept_match.group(1)) != 67108855:
    raise SystemExit("gAccept mask differs from the audited literal")
accept_mask = int(accept_match.group(1))

expected_defs = {
    "f3A": ".app (.app .s .s) .s",
    "f3P": ".app (.app .s f3A) .s",
    "f3D": ".app (.app .s f3P) (.app .s (.hole 0))",
    "f3Seed": ".app (.app (.app .s (.app .s .s)) .s) f3D",
}
for name, expected in expected_defs.items():
    match = re.search(rf"^def {name} : Template := (.+)$", source, re.M)
    if match is None or match.group(1).strip() != expected:
        raise SystemExit(f"{name} differs from the audited syntax")

S, H = "S", "h"


def app(left, right):
    return (left, right)


seed_a = app(app(S, S), S)
seed_p = app(app(S, seed_a), S)
seed_d = app(app(S, seed_p), app(S, H))
seed = app(app(app(S, app(S, S)), S), seed_d)


@lru_cache(None)
def pure_trees(leaves):
    if leaves == 1:
        return (S,)
    out = []
    for left_size in range(1, leaves):
        right_size = leaves - left_size
        for left in pure_trees(left_size):
            for right in pure_trees(right_size):
                out.append(app(left, right))
    return tuple(out)


siblings = tuple(
    term for size in range(1, 5) for term in pure_trees(size)
)


@lru_cache(None)
def eval_f3(term):
    if term == S:
        return 0
    if term == H:
        return 1
    return f3[eval_f3(term[0])][eval_f3(term[1])]


@lru_cache(None)
def eval_g(term):
    if term == S:
        return 0
    if term == H:
        return 1
    return g[eval_g(term[0])][eval_g(term[1])]


def leaves(term):
    if term in (S, H):
        return 1
    return leaves(term[0]) + leaves(term[1])


def exact_redex_args(term):
    if term in (S, H):
        return None
    args = []
    head = term
    while head not in (S, H):
        args.append(head[1])
        head = head[0]
    if head != S or len(args) != 3:
        return None
    return tuple(reversed(args))


def contract(args):
    a, b, c = args
    return app(app(a, c), app(b, c))


def successors(term, address=()):
    args = exact_redex_args(term)
    if args is not None:
        yield address, contract(args)
    if term not in (S, H):
        for redex_address, reduct in successors(term[0], address + ("L",)):
            yield redex_address, app(reduct, term[1])
        for redex_address, reduct in successors(term[1], address + ("R",)):
            yield redex_address, app(term[0], reduct)


def show(term):
    if term in (S, H):
        return term
    return f"({show(term[0])} {show(term[1])})"


contexts = {seed}
layers = [contexts]
for _ in range(3):
    next_contexts = set()
    for context in contexts:
        for sibling in siblings:
            next_contexts.add(app(context, sibling))
            next_contexts.add(app(sibling, context))
    contexts = next_contexts
    layers.append(contexts)

checked_contexts = 0
state3_contexts = 0
redexes_checked = 0
second_step_redexes_checked = 0
third_step_redexes_checked = 0
hit = None
for depth, layer in enumerate(layers):
    for context in sorted(layer, key=lambda term: (leaves(term), show(term))):
        if eval_f3(context) != 3:
            continue
        state3_contexts += 1
        if eval_g(context) != 3:
            raise SystemExit("pure-context G state is not the expected sink state 3")
        checked_contexts += 1
        for address, reduct in successors(context):
            redexes_checked += 1
            if (accept_mask >> eval_g(reduct)) & 1:
                hit = (depth, context, (address,), reduct, 1)
                break
            for second_address, second_reduct in successors(reduct):
                second_step_redexes_checked += 1
                if (accept_mask >> eval_g(second_reduct)) & 1:
                    hit = (
                        depth, context, (address, second_address),
                        second_reduct, 2,
                    )
                    break
                for third_address, third_reduct in successors(second_reduct):
                    third_step_redexes_checked += 1
                    if (accept_mask >> eval_g(third_reduct)) & 1:
                        hit = (
                            depth, context,
                            (address, second_address, third_address),
                            third_reduct, 3,
                        )
                        break
                if hit is not None:
                    break
            if hit is not None:
                break
        if hit is not None:
            break
    if hit is not None:
        break

if hit is None:
    print(f"context_depth_cap={len(layers) - 1}")
    print("pure_sibling_leaf_cap=4")
    print(f"generated_contexts_by_depth={[len(layer) for layer in layers]}")
    print(f"state3_contexts_checked={checked_contexts}")
    print(f"context_redexes_checked={redexes_checked}")
    print(f"second_step_redexes_checked={second_step_redexes_checked}")
    print(f"third_step_redexes_checked={third_step_redexes_checked}")
    print("accepted_descendant_through_three_steps_found=False")
else:
    depth, context, addresses, reduct, steps = hit
    print(f"context_depth={depth}")
    print(f"pure_sibling_leaf_cap=4")
    print(f"generated_contexts_by_depth={[len(layer) for layer in layers]}")
    print(f"state3_contexts_checked={checked_contexts}")
    print(f"context_redexes_checked={redexes_checked}")
    print(f"second_step_redexes_checked={second_step_redexes_checked}")
    print(f"third_step_redexes_checked={third_step_redexes_checked}")
    print(f"accepted_descendant_found_at_steps={steps}")
    print(f"context={show(context)}")
    print(f"redex_addresses={[''.join(address) or 'root' for address in addresses]}")
    print(f"reduct={show(reduct)}")
    print(f"reduct_g_state={eval_g(reduct)}")

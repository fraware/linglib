"""Finite semantic controls for Phase VII. Python 3.10+, standard library."""
from itertools import product
from bilateral import apply


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def subsets(items):
    items = tuple(items)
    for mask in range(1 << len(items)):
        yield {x for i, x in enumerate(items) if mask & (1 << i)}


def run(form, state, joint=True):
    p, n, u = apply(form, state, preserve=True, local_denial=joint, separate=joint)
    if joint:
        def parents(output):
            return {i for i in state if any(i[0] == w and i[1] <= g for w, g in output)}
        check(not p & n and not parents(p) & parents(n), form, state)
        check(u == state - parents(p) - parents(n), form, state)
    return p, n, u


def polarity():
    # Two observations per sign, ordered by 0 <= 1. Enumerate every
    # realizability relation and compare maximality with mutual polars.
    upper = [set(), {1}, {0, 1}]
    total = 0
    for legal in subsets(product(range(2), repeat=2)):
        def polar(p, k):
            return {y for y in range(2) if not any(a in p and y <= b for a, b in k)}
        safe = [(p, n) for p, n in product(upper, repeat=2)
                if not any(a in p and b in n for a, b in legal)]
        for p, n in safe:
            sat = not any(p <= q and n <= m and (p, n) != (q, m) for q, m in safe)
            mutual = n == polar(p, legal) and p == polar(n, {(b, a) for a, b in legal})
            check(sat == mutual, legal, p, n)
            total += sat
    print("Mutually maximal policies across 16 relations:", total)


def binding():
    ds = (0, 1)
    state = {(i, frozenset()) for i in ds}
    tables = list(subsets(product(ds, ds)))
    changes = fc = dual_changes = 0
    for a, b in product(tables, repeat=2):
        def unary(t):
            return ("atom", {(i, x, x) for i, x in t}, "x", "x")
        def some(f):
            return ("some", "x", ds, f)
        left = some(unary(a))
        scope = ("and", left, unary(b))
        inner = some(("and", unary(a), unary(b)))
        expected = {(i, frozenset({("x", x)})) for i, x in a & b}
        check(run(scope, state)[0] == run(inner, state)[0] == expected, a, b)
        modal = ("might", scope)
        old, new = run(modal, state, False), run(modal, state)
        check(new[0] == old[0], a, b)
        changes += old != new
        f = ("might", ("modal", ("not", left), unary(b)))
        yes = bool(a & b) and len({i for i, _ in a}) < 2
        check(run(f, state)[0] == (state if yes else set()), a, b)
        denial = ("not", ("negative_gate", left, ("not", unary(b))))
        check(run(("might", denial), state)[0] == run(f, state)[0], a, b)
        dual_changes += run(denial, state)[0] != run(f[1], state)[0]
        fc += yes
    check((changes, fc, dual_changes) == (40, 56, 16), changes, fc, dual_changes)
    print("Changed inner De Morgan outputs:", dual_changes)
    print("256 tables. Changed modal triples and positive free choices:", changes, fc)


def nested(depth):
    # A branch label is a static world property. The last coordinate
    # distinguishes a mixed world from a world with a successful report.
    m = 2 ** depth
    state = [((k, w), frozenset({("y", y)}))
             for k in range(m) for w, y in [(0, 0), (0, 1), (1, 1)]]
    r = {((k, w), 1, 0) for k in range(m) for w in range(2)}
    b = {((k, 1), 1, 0) for k in range(m)}
    ex = ("some", "x", (0,), ("atom", r, "y", "x"))
    f = ("might", ("modal", ("not", ex), ("atom", b, "y", "x")))
    for bit in range(depth):
        a = ("static", {w for w, _ in state if w[0] & (1 << bit)})
        f = ("and", ("might", ("and", a, f)), ("might", ("and", ("not", a), f)))
    best, count = len(state) + 1, 0
    for s in subsets(state):
        old = run(f, s, False)[0]
        new = run(f, s)[0]
        base = all(state[3*k] in s and state[3*k+2] in s for k in range(m))
        blocked = any(state[3*k+1] in s for k in range(m))
        check(new == (s if base else set()), depth, s)
        check(old == (s if base and not blocked else set()), depth, s)
        if old != new:
            count += 1
            best = min(best, len(s))
    check((count, best) == (2**m - 1, 2*m + 1), depth, count, best)
    print("depth, subcontexts, differences, minimum:", depth, 2**len(state), count, best)


if __name__ == "__main__":
    polarity()
    binding()
    for n in range(3):
        nested(n)

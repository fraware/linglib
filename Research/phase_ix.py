"""One rebound occurrence in a fixed relational signature."""
from bilateral import apply


def instance(n):
    rows = [(0, frozenset({("x", i)})) for i in range(n + 1)]
    domain = range(n + 2)
    a = ("atom", {(0, i, i) for i in range(n)}, "x", "x")
    equal = ("atom", {(0, i, i) for i in domain}, "x", "z")
    edges = {(0, i, (i + 1) % n) for i in range(n)}
    edges.update({(0, 0, n), (0, n, n + 1)})
    step = ("some", "x", domain, ("atom", edges, "z", "x"))
    scope = ("and", a, ("some", "z", domain, ("and", equal, step)))
    box = ("not", ("might", ("not", scope)))
    return rows, ("and", box, ("might", ("not", a)))


def check(n):
    rows, formula = instance(n)
    for mask in range(1 << len(rows)):
        state = {p for i, p in enumerate(rows) if mask & (1 << i)}
        for preserve, local, separate in [(True, False, False), (True, True, True),
                                          (False, False, False)]:
            yes = apply(formula, state, preserve=preserve,
                        local_denial=local, separate=separate)[0]
            expect = (not separate and (len(state) == len(rows) if preserve
                                        else rows[-1] in state and len(state) > 1))
            if yes != (state if expect else set()):
                raise AssertionError((n, mask, preserve, separate, yes, expect))
    return 3 * (1 << len(rows))


if __name__ == "__main__":
    print(sum(check(n) for n in range(2, 7)), "single-occurrence checks passed")

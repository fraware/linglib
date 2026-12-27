"""Fixed formula for directional separation. Input clauses are sets of signed integers."""
from itertools import product

from bilateral import apply


def neg(f):
    return ("not", f)


def seq(f, g):
    return ("and", f, g)


def either(f, g):
    return neg(seq(neg(f), neg(g)))


def may(f):
    return ("might", f)


def encode(clauses):
    if not clauses:
        raise ValueError("use at least one clause")
    literals = {lit for c in clauses for lit in c}
    if 0 in literals:
        raise ValueError("0 is not a literal")
    m = len(clauses)
    a = [("a", i) for i in range(m)]
    b = [("b", i) for i in range(m)]
    nodes = set(a + b) | literals
    dummy = ("outside", 0)
    domain = nodes | {dummy}

    def atom(items):
        return ("atom", {(0, i, i) for i in items}, "x", "x")

    def miss(edges):
        equal = ("atom", {(0, i, i) for i in domain}, "x", "z")
        pred = ("atom", {(0, j, i) for j, i in edges}, "z", "x")
        return neg(("some", "z", domain, seq(equal, ("some", "x", domain, pred))))

    ab = {(b[i], a[i]) for i in range(m)} | {(j, dummy) for j in nodes - set(a)}
    ba = {(a[(i + 1) % m], b[i]) for i in range(m)} | {(j, dummy) for j in nodes - set(b)}
    if any(any(x > 0 for x in c) and any(x < 0 for x in c) for c in clauses):
        raise ValueError("use monotone clauses")
    pos = {x for x in literals if x > 0}
    p_targets = {a[i] for i, c in enumerate(clauses) if all(x > 0 for x in c)}
    n_targets = set(a) - p_targets
    suppress = {(x, -x if -x in literals else dummy) for x in pos}
    p_edges = {(x, a[i]) for i, c in enumerate(clauses) for x in c if x > 0}
    n_edges = {(x, a[i]) for i, c in enumerate(clauses) for x in c if x < 0}
    p_edges |= {(j, dummy) for j in nodes - p_targets}
    n_edges |= {(j, dummy) for j in nodes - n_targets}
    # The suppression step also retains all clause rows.
    bad = either(either(may(miss(ab)), may(miss(ba))),
                 either(may(miss(p_edges)), may(seq(miss(suppress), miss(n_edges)))))
    q = seq(atom(a), ("some", "x", domain, ("static", {0})))
    gate = seq(neg(may(neg(q))), may(neg(q)))
    return nodes, seq(may(atom([a[0]])), either(gate, bad))


def run(f, chosen, revised):
    s = {(0, frozenset({("x", x)})) for x in chosen}
    return bool(apply(f, s, preserve=True, local_denial=revised, separate=revised)[0])


def expected(clauses, chosen):
    return (all((k, i) in chosen for i in range(len(clauses)) for k in ("a", "b"))
            and all(any(x in chosen and (x > 0 or -x not in chosen) for x in c)
                    for c in clauses))


def regression():
    trials = 0
    for clauses in [[set()], [{1}], [{-1}], [{1}, {-1}], [{1, 2}, {-1, -2}]]:
        nodes, f = encode(clauses)
        found = False
        for bits in product([False, True], repeat=len(nodes)):
            chosen = {v for v, bit in zip(sorted(nodes, key=str), bits) if bit}
            raw, new = run(f, chosen, False), run(f, chosen, True)
            if (raw and not new) != expected(clauses, chosen):
                raise AssertionError((clauses, chosen, raw, new))
            found |= raw and not new
            trials += 1
        variables = {abs(x) for c in clauses for x in c}
        sat = any(all(any(val[abs(x)] == (x > 0) for x in c) for c in clauses)
                  for val in (dict(zip(variables, bits))
                              for bits in product([False, True], repeat=len(variables))))
        if found != sat:
            raise AssertionError((clauses, found, sat))
    print(trials, "full signed formula comparisons passed")


if __name__ == "__main__":
    regression()

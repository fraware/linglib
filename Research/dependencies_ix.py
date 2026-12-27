"""Finite tests for explicit support tables and the copied-register translation.

Table k maps each required row i to the possible producers j. The empty
list of obligations is allowed. All computations use finite integer sets.
"""
from itertools import combinations, product

from bilateral import apply


def greatest(rows, tables):
    """Simultaneously discard unsupported rows until the set is stable."""
    remaining = set(rows)
    while True:
        keep = {i for i in remaining if all(row[i] & remaining for row in tables)}
        if keep == remaining:
            return remaining
        remaining = keep


def subsets(items):
    for k in range(len(items) + 1):
        for part in combinations(items, k):
            yield set(part)


def supported(s, tables):
    return all(any(j in s for j in table[i]) for table in tables for i in s)


def translate(domain, tables):
    """Copy x to z, rebind x and check the extensional edge predicate."""
    eq = ("atom", {(0, i, i) for i in domain}, "x", "z")
    result = ("static", {0})
    for table in tables:
        pred = ("atom", {(0, j, i) for i in domain for j in table[i]}, "z", "x")
        body = ("some", "z", domain, ("and", eq, ("some", "x", domain, pred)))
        result = ("and", result, ("not", ("might", ("not", body))))
    return result


def compare():
    domain = range(2)
    matrices = list(product(list(subsets(domain)), repeat=2))
    calls = 0
    for tables in product(matrices, repeat=2):
        f = translate(domain, tables)
        union = set()
        for s in subsets(domain):
            state = {(0, frozenset({("x", i)})) for i in s}
            out = apply(f, state, preserve=True)[0]
            accepted = supported(s, tables)
            if out != (state if accepted else set()):
                raise AssertionError((tables, s, out))
            if accepted:
                union.update(s)
            calls += 1
        if union != greatest(domain, tables):
            raise AssertionError((tables, union))
    return calls


def vertex_checks():
    n = 4
    vertices = range(n)
    trials = 0
    for graph in subsets(list(combinations(vertices, 2))):
        edges = sorted(graph)
        m = len(edges)
        if not m:
            continue
        cycle = [{i} for i in vertices] + [{n+(i+1) % m} for i in range(m)]
        endpoints = [{i} for i in vertices] + [set(e) for e in edges]
        cost = min(len(s) for s in subsets(range(n+m))
                   if n in s and supported(s, (cycle, endpoints)))
        cover = min(len(c) for c in subsets(vertices)
                    if all(i in c or j in c for i, j in edges))
        if cost != cover + m:
            raise AssertionError((graph, cost, cover))
        trials += 1
    return trials


if __name__ == "__main__":
    print(compare(), "translation checks and", vertex_checks(), "cover reductions passed")

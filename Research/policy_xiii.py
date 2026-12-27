"""Decide boundedness for finite-state policies over canonical six-step blocks."""
from itertools import product


def bound(transitions, start, final):
    """Return None for unbounded, 0 for no witness, else the exact maximum.

    A transition consumes one block of six fresh stations and six links.
    Parallel edges are immaterial. The empty walk is excluded.
    """
    n = len(transitions)
    states = set(range(n))
    if start not in states or not set(final) <= states or any(
            not set(row) <= states for row in transitions):
        raise ValueError("state outside the finite policy")
    reach = {start}
    best = 0
    for blocks in range(1, 2*n):
        reach = {j for i in reach for j in transitions[i]}
        if reach.intersection(final):
            if blocks >= n:
                return None
            best = 12*blocks + 1
    return best


def oracle(graph, start, final):
    # Independent reference via transitive closure and longest simple paths.
    n = len(graph)
    closure = [set(row) for row in graph]
    for k in range(n):
        for row in closure:
            if k in row:
                row.update(closure[k])
    for i in closure[start] | {start}:
        if i in closure[i] and closure[i] & final:
            return None

    def visit(i, seen):
        best = 12*len(seen)+1 if seen and i in final else 0
        for j in graph[i] - seen - {i}:
            best = max(best, visit(j, seen | {i}))
        return best
    return visit(start, set())


if __name__ == "__main__":
    count = 0
    for size in (1, 2, 3):
        subsets = [{i for i in range(size) if mask >> i & 1} for mask in range(1 << size)]
        for graph in product(subsets, repeat=size):
            for target in subsets:
                for source in range(size):
                    if bound(graph, source, target) != oracle(graph, source, target):
                        raise AssertionError((graph, source, target))
                    count += 1
    print(count, "finite policies")

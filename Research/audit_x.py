"""Small independent exhaustive checks of three abstract Phase X arguments."""
from itertools import permutations, product


def subsets(n):
    for mask in range(1 << n):
        yield {j for j in range(n) if mask & (1 << j)}


def witnesses():
    # 3 vertices, two distinct certificates per possible directed edge.
    edges = [(i, j, k) for i in range(3) for j in range(3) if i != j for k in range(2)]
    count = 0
    for indices in subsets(len(edges)):
        graph = {edges[i] for i in indices}
        feasible = [len(v) + len(d) for v in subsets(3) if v for d in subsets(2)
                    if all(any((i, j, k) in graph for j in v for k in d) for i in v)]
        costs = []
        for n in (2, 3):
            for path in permutations(range(3), n):
                for labels in product(range(2), repeat=n):
                    if all((path[i], path[(i+1) % n], labels[i]) in graph for i in range(n)):
                        costs.append(n + len(set(labels)))
        if min(feasible, default=None) != min(costs, default=None):
            raise AssertionError(graph)
        count += 1
    return count


def monotone():
    # All nonempty families of nonempty monotone clauses on two variables.
    choices = [frozenset(sign * (i+1) for i in s)
               for s in subsets(2) if s for sign in (-1, 1)]
    count = 0
    for ids in subsets(len(choices)):
        if not ids:
            continue
        clauses = [choices[i] for i in ids]
        sat = any(all(any(val[abs(x)-1] == (x > 0) for x in c) for c in clauses)
                  for val in product((False, True), repeat=2))
        tokens = list(set().union(*clauses))
        found = False
        for selected in subsets(len(tokens)):
            s = {tokens[i] for i in selected}
            live = {x for x in s if x > 0 or -x not in s}
            found |= all(c & live for c in clauses)
        if found != sat:
            raise AssertionError(clauses)
        count += 1
    return count


def tight():
    # Each global request needs a distinguished row and every local witness.
    count = 0
    for g, local in product(range(1, 4), range(4)):
        n = g * (local + 1)
        for selection in subsets(n):
            seen = all(i*(local+1)+local in selection and
                       all(i*(local+1)+j in selection for j in range(local))
                       for i in range(g))
            if seen != (len(selection) == n):
                raise AssertionError((g, local, selection))
            count += 1
    return count


if __name__ == "__main__":
    print(witnesses(), "labelled graphs,", monotone(), "clause families,",
          tight(), "support subsets checked")

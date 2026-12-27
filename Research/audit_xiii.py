"""Finite-domain SAT controls and modal refinement on binary-reset stars."""
from itertools import product
from bilateral import apply
from sat_x import seq, either, neg, may


def formula(clauses, m):
    # Dense codes including unused variable signs. Include all intermediate
    # numbers to ensure gaps in the row coding cannot serve as selected rows.
    a = [4*i+1 for i in range(len(clauses))]
    b = [v+1 for v in a]
    literals = {j: 4*(abs(j)-1)+(3 if j > 0 else 4)
                for j in range(-m, m+1) if j}
    nodes = set(a+b) | set(literals.values())
    domain = range(max(nodes)+1)

    def atom(values):
        return "atom", {(0, i, i) for i in values}, "x", "x"

    def miss(r, targets=None):
        if targets is not None:
            r = r | {(i, 0) for i in nodes-targets}
        eq = ("atom", {(0, i, i) for i in domain}, "x", "z")
        edge = ("atom", {(0, i, j) for i, j in r}, "z", "x")
        return neg(("some", "z", domain, seq(eq, ("some", "x", domain, edge))))

    def signed(positive):
        targets = {a[i] for i, c in enumerate(clauses) if all(j > 0 for j in c) == positive}
        return miss({(literals[j], a[i]) for i, c in enumerate(clauses)
                     for j in c if a[i] in targets}, targets)

    left = miss(set(zip(b, a)), set(a))
    right = miss(set(zip(a[1:]+a[:1], b)), set(b))
    clean = miss({(literals[j], literals[-j]) for j in range(1, m+1)})
    bad = either(may(left), either(may(right), either(may(signed(True)),
                 may(seq(clean, signed(False))))))
    first = atom([1])
    q = seq(first, ("some", "x", domain, ("static", {0})))
    gate = seq(neg(may(neg(q))), may(neg(q)))
    return sorted(nodes), seq(may(first), either(gate, bad)), a+b, literals


def check_sat():
    trials = 0
    for m, clauses in [(0, [()]), (1, [(1,)]), (1, [(-1,)]),
                       (1, [(1,), (-1,)]), (2, [(1, 2), (-1, -2)])]:
        nodes, f, clock, lit = formula(clauses, m)
        found = False
        for bits in product([False, True], repeat=len(nodes)):
            sel = {j for j, keep in zip(nodes, bits) if keep}
            team = {(0, frozenset({("x", j)})) for j in sel}
            revised = apply(f, team, preserve=True, separate=True, local_denial=True)[0]
            raw = apply(f, team, preserve=True, native=True)[0]
            truth = set(clock) <= sel and all(any(
                lit[j] in sel and (j > 0 or lit[-j] not in sel) for j in c) for c in clauses)
            if (bool(raw) and not revised) != truth:
                raise AssertionError((clauses, sel))
            trials += 1
            found |= truth
        sat = any(all(any(val[abs(j)-1] == (j > 0) for j in c) for c in clauses)
                  for val in product([False, True], repeat=m))
        if sat != found:
            raise AssertionError(clauses)
    print(trials, "finite SAT subteams")


def star_count(k):
    # Full canonical forest. Refinement uses the reflexive assignment
    # order in both directions. Global tests are constant within a frame.
    labels, up, down = [], [], []
    for r in range(k):
        for mask in range(1 << k):
            if mask == 1 << r:
                continue
            root = len(labels)
            labels.append(r)
            up.append({root})
            down.append({root})
            for t in range(k):
                if mask >> t & 1:
                    leaf = len(labels)
                    labels.append(t)
                    up[root].add(leaf)
                    up.append({leaf})
                    down.append({root, leaf})
    for _ in range(3):
        kinds = {}
        labels = [kinds.setdefault((x, frozenset(labels[j] for j in a),
                                    frozenset(labels[j] for j in b)), len(kinds))
                  for x, a, b in zip(labels, up, down)]
    if len(set(labels)) != len(labels) or len(labels) != k*((1 << k)+k*(1 << (k-1))-2):
        raise AssertionError(k)
    print(k, "labels", len(labels), "distinct modal types")


if __name__ == "__main__":
    for size in range(1, 9):
        star_count(size)
    check_sat()

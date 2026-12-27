"""Finite differential tests of the two-register obstruction. Python 3.10+."""
from itertools import product

from bilateral import apply


def formula(n, *, fresh=False, gated=False):
    """Expand box using sign exchange. Only the inner conjunctions vary."""
    truth = ("static", {0})
    equal = ("atom", {(0, i, i) for i in range(n)}, "x", "y")
    op = "negative_gate" if gated else "and"

    def box(f):
        return ("not", ("might", ("not", f)))

    q = (op, equal, ("some", "z" if fresh else "y", range(n), truth))
    u = (op, ("not", equal), ("some", "w" if fresh else "x", range(n), truth))
    return ("and", ("and", box(q), box(u)), ("might", ("not", q)))


def subsets(rows):
    for mask in range(1 << len(rows)):
        yield {r for i, r in enumerate(rows) if mask & (1 << i)}


def verify(n, rows, *, ring):
    plain, novel, gated = formula(n), formula(n, fresh=True), formula(n, gated=True)
    for team in subsets(rows):
        state = {(0, frozenset({("x", x), ("y", y)})) for x, y in team}
        diag = {x for x, y in team if x == y}
        incoming = {y for x, y in team if x != y}
        closure = bool(team) and all(x in diag and y in incoming for x, y in team)
        if ring and closure != (len(team) == len(rows)):
            raise AssertionError(("ring", team))
        cases = [
            ("original", plain, True, False, False, closure),
            ("local", plain, True, True, False, closure),
            ("certified", plain, True, True, True, False),
            ("domain", plain, False, False, False, bool(diag and incoming)),
            ("fresh", novel, True, False, False, False),
            ("132", gated, True, False, False, False),
        ]
        for label, f, preserve, local, separate, expected in cases:
            result = apply(f, state, preserve=preserve, local_denial=local,
                           separate=separate)[0]
            if result != (state if expected else set()):
                raise AssertionError((label, team, result, expected))
    return (1 << len(rows)) * len(cases)


if __name__ == "__main__":
    total = verify(3, list(product(range(3), repeat=2)), ring=False)
    for size in range(2, 6):
        cycle = [((i + j) % size, i) for i in range(size) for j in (0, 1)]
        total += verify(size, cycle, ring=True)
    print(total, "signed-interpreter positive output checks passed")

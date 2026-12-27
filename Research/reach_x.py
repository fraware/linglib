"""Generate heterogeneous input rows by conditional introductions and one reset."""
from bilateral import apply
from partial_ix import make


def neg(f):
    return ("not", f)


def either(f, g):
    return neg(("and", neg(f), neg(g)))


def execute(n, tagged, *, modal=False):
    alternative = (lambda f, g: ("modal", f, g)) if modal else either
    vertices, links, test = make(n, tagged)
    rows = [dict(g) for _, g in vertices + links]
    domain = range(len(rows))
    coordinates = sorted({key for row in rows for key in row}, key=str)
    truth = ("static", {0})
    seed = ("some", "seed", domain, truth)
    reset = ("some", "seed", domain, ("atom", {(0, 1, 1)}, "seed", "seed"))
    program = [seed]
    for key in coordinates:
        graph = {(0, i, row[key]) for i, row in enumerate(rows) if key in row}
        child = ("some", key, domain, ("atom", graph, "seed", key))
        skip = ("atom", {(0, i, i) for i, row in enumerate(rows) if key not in row}, "seed", "seed")
        program.append(alternative(skip, child))
    for revised, preserve in ((False, True), (True, True), (False, False)):
        def run(f, state):
            return apply(f, state, preserve=preserve, local_denial=revised, separate=revised)

        state = {(0, frozenset())}
        for f in program:
            state, no, failure = run(f, state)
            if no or failure or len(state) != len(rows):
                raise AssertionError(("generation", n, tagged, f, state))
        if not run(test, state)[0]:
            raise AssertionError("fresh control must accept under both readings")
        _, _, failed = run(reset, state)
        if len(failed) != (len(rows) - 1 if preserve else 0):
            raise AssertionError("bare reset should lose old assignments")
        state, no, failure = run(alternative(truth, reset), state)
        if no or failure:
            raise AssertionError("disjunctive reset must preserve subsistence")
        state, _, failure = run(("atom", {(0, 1, 1)}, "seed", "seed"), state)
        if failure:
            raise AssertionError("seed filter must be total")
        target = {(0, frozenset((r | {"seed": 1}).items())) for r in rows}
        yes, denied, failed = run(test, state)
        if revised and (denied or failed != state):
            raise AssertionError(("expected undefined", n, tagged, denied, failed))
        if not revised and (yes != state or (preserve and denied) or failed):
            raise AssertionError("expected exclusive success")
        if state != target or bool(run(test, state)[0]) == revised:
            raise AssertionError(("reset", n, tagged, revised))
    return len(program) + 2


if __name__ == "__main__":
    for n in (3, 6, 9):
        for mode in (False, True):
            print(n, "vertices, modal", mode, "lengths",
                  [execute(n, t, modal=mode) for t in (False, True)])

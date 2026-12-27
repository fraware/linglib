"""Small independent interpreter for the clauses used in (117) and (120).

A point is (world, assignment). Assignments are immutable sets of bindings.
Include static tests, atoms, negation, existential binding, conjunction,
modal disjunction, the dual negative gate and epistemic possibility. Use duality for the universal.
Python 3.10+, standard library only.
"""
from itertools import product


def worlds(state):
    return {w for w, _ in state}


def apply(form, state, *, preserve, local_denial=False, guard=False, separate=False, native=False):
    """Return positive, negative and failure outputs, in that order.

    native selects Linglib existential denial by lower closure.
    separate selects Joint's positive-priority model at every node.
    The older existential-only guard remains a separate experiment.
    """
    if native and (not preserve or local_denial or guard or separate):
        raise ValueError("native uses pooled scope with value-preserving lower closure")
    if separate and (not preserve or not local_denial or guard):
        raise ValueError("separate requires value descent and local denial alone")
    def run(f, s):
        return apply(f, s, preserve=preserve, local_denial=local_denial,
                     guard=guard, separate=separate, native=native)

    def descends(g, h):
        return g <= h if preserve else dict(g).keys() <= dict(h).keys()

    match form:
        case ("atom", table, y, x):
            yes, no = set(), set()
            for w, g in state:
                m = dict(g)
                if y in m and x in m:
                    (yes if (w, m[y], m[x]) in table else no).add((w, g))
        case ("static", ws):
            yes = {(w, g) for w, g in state if w in ws}
            no = state - yes
        case ("might", p):
            pos, neg, _ = run(p, state)
            yes = state if pos else set()
            no = state if (not separate or not pos) and all(any(v == w and descends(g, h) for v, h in neg)
                              for w, g in state) else set()
        case ("not", p):
            no, yes, _ = run(p, state)
        case ("some", index, domain, body):
            extended = {(w, frozenset((dict(g) | {index: a}).items()))
                        for w, g in state for a in domain}
            yes, other, _ = run(body, extended)
            keep = worlds(other) - worlds(yes)
            no = {(w, g) for w, g in state if w in keep}
            if native:
                def covered(w, g, cell):
                    return any(v == w and g <= h for v, h in cell)
                no = {(w, g) for w, g in state if covered(w, g, other)
                      and not covered(w, g, yes)}
            if local_denial:
                # The positive update is still computed on the pooled input.
                no = set()
                for w, g in state:
                    fiber = {(w, frozenset((dict(g) | {index: a}).items())) for a in domain}
                    hit, miss, _ = run(body, fiber)
                    if miss and not hit:
                        no.add((w, g))
                if guard:
                    # Veto denials with a pooled value-preserving positive descendant.
                    no = {(w, g) for w, g in no
                          if not any(w == v and g <= h for v, h in yes)}
        case (("and" | "modal" | "negative_gate") as op, p, q):
            a, b, c = (run(q, row) for row in run(p, state))
            if op != "modal":
                left, right = set.union(*b), a[1] | b[1] | c[1]
                yes, no = a[0], left | right
                if op == "negative_gate" and not (left and right):
                    no = set()
            else:
                first, second = set.union(*a), a[0] | b[0] | c[0]
                yes, no = (first | second if first and second else set()), b[1]
        case _:
            raise ValueError(form)
    if separate:
        # Keep negative rows only outside the positive output and
        # outside every upward cone of a positively supported input.
        supported = {(w, g) for w, g in state if any(v == w and g <= h for v, h in yes)}
        no = {(w, h) for w, h in no - yes
              if not any(w == v and g <= h for v, g in supported)}
    failure = {(w, g) for w, g in state
               if not any(w == v and descends(g, h) for v, h in yes | no)}
    return yes, no, failure


def formulas(read, report, z):
    """Use a single two-element domain for both index positions."""
    def exists(index, f):
        return ("some", index, (0, 1), f)

    def first(i):
        return ("not", exists("x", ("atom", read, i, "x")))

    def second(i):
        return ("atom", report, i, "x")

    modal = ("modal", first("y"), second("y"))
    premise = ("not", exists("y", ("not", modal)))
    conclusion = ("and", exists("y", first("y")),
                  exists(z, ("and", ("not", first(z)), second(z))))
    return premise, conclusion


def check():
    state = {(w, frozenset()) for w in (0, 1)}
    all_pairs = set(product((1,), (0, 1), (0, 1)))
    # Look at the exact signs, including negative support and failure,
    # for the two-world countermodel, its singleton restrictions and controls.
    for preserve, z in product((False, True), ("y", "z")):
        premise, conclusion = formulas(all_pairs, all_pairs, z)
        out, no, fail = apply(premise, state, preserve=preserve)
        if out != state or no or fail:
            raise AssertionError((preserve, z, out, no, fail))
        yes, denied, failed = apply(conclusion, out, preserve=preserve)
        if yes or worlds(denied) != {0, 1} or failed:
            raise AssertionError((preserve, z, yes, denied, failed))
        for p in state:
            if apply(premise, {p}, preserve=preserve)[0]:
                raise AssertionError(("singleton", preserve, z, p))
        # Only world zero survives if a single read pair lacks a report.
        broken, _ = formulas(all_pairs, all_pairs - {(1, 0, 0)}, z)
        result = apply(broken, state, preserve=preserve)[0]
        if worlds(result) != {0} or apply(broken, result, preserve=preserve)[0]:
            raise AssertionError(("retraction", preserve, z, result))
    print("Both descent relations and both indexings passed. Premise accepted, "
          "conclusion denied throughout, no failure in either update.")


if __name__ == "__main__":
    check()

"""Cross-check the Lean reductions against Phase V's bilateral interpreter.

Python 3.10+. Every assertion remains active with python -O.
"""
from itertools import product
from bilateral import apply


def check(ok, *data):
    if not ok:
        raise AssertionError(data)


def subsets(items):
    items = tuple(items)
    for mask in range(1 << len(items)):
        yield frozenset(x for i, x in enumerate(items) if mask & (1 << i))


def observe(f, state, guarded, preserve=True):
    return apply(f, state, preserve=preserve, local_denial=guarded, guard=guarded)


def scope(read, report, domain, op):
    some = ("some", "x", domain, ("atom", read, "y", "x"))
    test = ("atom", report, "y", "x")
    return ("might", (op, ("not", some) if op == "modal" else some, test))


def modal_conflicts():
    # One row per world. Test all tables, including predicates outside R.
    for nw, nx in product((1, 2), repeat=2):
        ws, ds = range(nw), tuple(range(nx))
        state = {(w, frozenset({("y", 0)})) for w in ws}
        tables = list(subsets(product(ws, [0], ds)))
        counts = [0, 0]
        for r, b in product(tables, repeat=2):
            empty = set(ws) - {w for w, _, _ in r}
            bad = {w for w, _, _ in r - b}
            hit = bool(r & b)
            for i, op in enumerate(("and", "negative_gate")):
                f = scope(r, b, ds, op)
                neg = len(empty | bad) == nw and (not i or bool(empty and bad))
                for guard, keep in product((False, True), repeat=2):
                    p, n, u = observe(f, state, guard, keep)
                    check(p == (state if hit else set()), r, b, op)
                    check(n == (state if neg else set()), r, b, op)
                    check(u == (state if not hit and not neg else set()), r, b)
                counts[i] += hit and neg
        print("rows, values, tables, clashes (61)/(132)", nw, nx, len(tables)**2, counts)
        check((counts[0] > 0) == (nx == 2), counts)
        check((counts[1] > 0) == (nx == nw == 2), counts)

    # Closed, single empty assignment. Moving the continuation inside
    # the binder preserves its positive update and changes modal denial.
    s = {(0, frozenset())}
    top = ("static", {0})
    a = ("atom", {(0, 1, 1)}, "x", "x")
    outer = ("and", ("some", "x", (0, 1), top), a)
    inner = ("some", "x", (0, 1), ("and", top, a))
    for guard, keep in product((False, True), repeat=2):
        def run(f):
            return observe(f, s, guard, keep)
        check(run(outer)[0] == run(inner)[0], guard)
        check(run(("might", outer)) == (s, s, set()), guard)
        check(run(("might", inner)) == (s, set(), set()), guard)


def choice():
    rows = list(product(range(2), repeat=2))
    changes = domain_clash = unstable = sharp = 0
    # Four statuses per input row suffice for the projections:
    # no pair, good only, bad only, both. Canonical representatives.
    for status in product(range(4), repeat=4):
        r = {(w, y, d) for (w, y), v in zip(rows, status)
             for d in (0, 1) if v & (1 << d)}
        b = {(w, y, 0) for w, y in rows}
        f = scope(r, b, (0, 1), "modal")
        widths = []
        for sub in subsets(range(4)):
            s = {(rows[i][0], frozenset({("y", rows[i][1])})) for i in sub}
            ws = {rows[i][0] for i in sub}
            readers = {rows[i][0] for i in sub if status[i]}
            bad = {i for i in sub if status[i] & 2}
            hit = any(status[i] & 1 for i in sub)
            orig = hit and bool(ws - readers)
            local = hit and any(not status[i] for i in sub)
            if orig != local:
                widths.append(len(sub))
                changes += 1
            for keep, guard in product((True, False), repeat=2):
                p, n, u = observe(f, s, guard, keep)
                pos = local if guard else orig
                neg = (bad == sub if keep else {rows[i][0] for i in bad} == ws)
                check(p == (s if pos else set()) and n == (s if neg else set())
                      and u == s - p - n, status, sub, keep, guard)
                if keep or not guard:
                    check(not p & n, status, sub)
                else:
                    domain_clash += bool(p & n)
        mixed = any(a[0] == b0[0] and not status[i] and status[j]
                    for i, a in enumerate(rows) for j, b0 in enumerate(rows))
        check(bool(widths) == bool(mixed and r & b), status, widths)
        if widths:
            unstable += 1
            sharp += min(widths) == 3
            check(min(widths) <= 3, widths)
    check(sharp and domain_clash, sharp, domain_clash)
    print("changed subcontexts, unstable profiles, need three, domain clashes",
          changes, unstable, sharp, domain_clash)


def plural():
    # Enumerate admissible successor matrices, then retain all maximal
    # defined parts by direct comparison. No canonical matrix is assumed.
    ys, xs = range(2), range(2)
    first = [a for a in subsets([None, *ys]) if a]
    checked = dummy_reader = 0
    for students in subsets(ys):
        outputs = [a for a in first if a - {None} <= students]
        for t in outputs:
            if any(t - {None} < other - {None} for other in outputs):
                continue
            active = t - {None}
            check(active == students, t)
            for r in subsets(product(ys, xs)):
                candidates = [m for m in subsets(product(active, [None, *xs]))
                              if {y for y, _ in m} == active
                              and all(x is None or (y, x) in r for y, x in m)]
                def defined(m):
                    return {(y, x) for y, x in m if x is not None}
                maxima = [m for m in candidates
                          if not any(defined(m) < defined(n) for n in candidates)]
                check(maxima, active, r)
                for m in maxima:
                    pairs = defined(m)
                    check(pairs == {(y, x) for y, x in r if y in students}, m, r)
                    dummy_reader += any((y, None) in m for y, _ in pairs)
                    checked += 1
    check(dummy_reader > 0, checked)
    print("maximal paths, paths with dummy reader", checked, dummy_reader)


if __name__ == "__main__":
    modal_conflicts()
    choice()
    plural()

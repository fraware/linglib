"""Full signed regressions for joint assertability and book availability."""
from bilateral import apply
from partial_ix import make


def mixed(p):
    return ("and", ("might", p), ("might", ("not", p)))


def wrapped(b):
    # z is fresh. Its two possible values create two disjoint copies.
    return ("some", "z", range(2), ("and", b, mixed(("atom", {(0, 0, 0), (0, 1, 1)}, "z", "z"))))


def signs(f, s, revised, preserve=True):
    return apply(f, s, preserve=preserve, local_denial=revised, separate=revised)


def check(n, private):
    v, e, b = make(n, private)
    extra = (1, frozenset())
    rows = v + e + [extra]
    f = wrapped(b)
    for mask in range(1 << len(rows)):
        s = {p for j, p in enumerate(rows) if mask & (1 << j)}
        a, d, u = signs(f, s, False, preserve=not private)
        x, y, z = signs(f, s, True)
        raw = extra in s and any(p in s for p in v)
        defect = any(p in s and (e[i] not in s or v[(i+1) % n] not in s)
                     for i, p in enumerate(v))
        lift = {(w, g | {("z", k)}) for w, g in s for k in range(2)}
        if a != (lift if raw else set()) or x != (lift if raw and defect else set()):
            raise AssertionError((n, private, mask, "positive"))
        if (bool(a) and not x) != (s == set(rows)):
            raise AssertionError((n, private, mask, "minimum"))
        if s == set(rows) and (d or u or y != s or z):
            raise AssertionError((n, private, mask, "signed", d, u, y, z))
    return 1 << len(rows)


def library():
    # z ranges over two dates, x over the two candidate books.
    # In world 0 only the first book is on loan. In world 1 the
    # referent is unresolved. The branch opens on different dates.
    unresolved = (0, frozenset())
    rows = {unresolved, (0, frozenset({("x", 0)})),
            (0, frozenset({("x", 1)})), (1, frozenset())}
    loan = ("atom", {(0, 0, 0)}, "x", "x")
    for mask in range(16):
        avail = {(w, i, i) for w in range(2) for i in range(2)
                 if mask & (1 << (2*w+i))}
        scope = ("and", ("might", ("not", loan)), mixed(("atom", avail, "z", "z")))
        f = ("some", "z", range(2), scope)
        a, d, u = signs(f, rows, False)
        x, y, z = signs(f, rows, True)
        if mask in (3, 12) and (len(a) != 8 or d or u or x or y != rows or z):
            raise AssertionError(("uniform dates", mask))
        if mask in (0, 15) and (a or x):
            raise AssertionError(("constant dates", mask))
        if signs(f, rows - {unresolved}, False)[0] != signs(f, rows - {unresolved}, True)[0]:
            raise AssertionError(("no shared ancestor", mask))
    return 16


if __name__ == "__main__":
    print(library(), "date tables")
    print(sum(check(n, mode) for n in (3, 6) for mode in (False, True)), "subteams")

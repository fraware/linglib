"""Finite comparison of printed denial and singleton-input denial.

Run from repository root with Python 3.10+. Every hypothesis is compared
against a separate set calculation. All states start with empty assignments.
"""
from itertools import product
from bilateral import apply, formulas, worlds

D = (0, 1)
STATE = {(w, frozenset()) for w in D}


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def subsets(items):
    items = tuple(items)
    for mask in range(1 << len(items)):
        yield {t for i, t in enumerate(items) if mask & (1 << i)}


def run(f, local, preserve=True):
    return apply(f, STATE, preserve=preserve, local_denial=local)


def neg(p):
    return ("not", p)


def diamond(p):
    return ("might", p)


def some(i, p):
    return ("some", i, D, p)


def check_predictions():
    # The modal in (97) tests the two sources of anaphoric support.
    # Negative conjunction in (132) uses the sign-dual of (92).
    tables = list(subsets(product(D, D)))
    counts = [0, 0, 0]
    for p, q in product(tables, repeat=2):
        a = ("atom", {(w, i, i) for w, i in p}, "x", "x")
        b = ("atom", {(w, i, i) for w, i in q}, "x", "x")
        ex = some("x", a)
        bath = ("modal", neg(ex), b)
        fc = diamond(bath)
        dual = diamond(neg(("negative_gate", ex, neg(b))))
        expected = bool(set(D) - worlds(p)) and bool(p & q)
        for preserve in (False, True):
            for f in (ex, neg(neg(ex)), bath, fc, dual):
                require(run(f, False, preserve) == run(f, True, preserve), f, preserve)
            for local in (False, True):
                def actual(f):
                    return run(f, local, preserve)
                require(actual(ex) == actual(neg(neg(ex))), p)
                require(actual(fc) == actual(dual), p, q)
                require(actual(fc)[0] == (STATE if expected else set()), p, q)
                require(actual(("and", ex, b))[0] == actual(some("x", ("and", a, b)))[0], p, q)
                # (118) remains problematic: denying the universal introduces x.
                not_all = neg(neg(some("x", neg(a))))
                require(actual(not_all)[0] == {(w, frozenset({("x", i)})) for w, i
                                               in product(D, D) if (w, i) not in p}, p)
        counts[0] += expected
    for p, q in product(subsets(D), repeat=2):
        a, b = ("static", p), ("static", q)
        for local in (False, True):
            wide = ("modal", diamond(a), diamond(b))
            require(run(wide, local)[0] == (STATE if p and q else set()), p, q)
            require(run(diamond(("modal", a, b)), local)[0] ==
                    (STATE if p and q else set()), p, q)
        counts[1] += bool(p and q)
        # A nonlocal scope distinguishes the negative clauses even on
        # empty assignments. Both worlds together support p or q.
        f = some("x", neg(("modal", a, b)))
        orig, repair = run(f, False), run(f, True)
        require(orig[0] == repair[0], p, q)
        require(worlds(orig[1]) == (p | q if p and q else set()), p, q)
        require(worlds(repair[1]) == p & q, p, q)
        counts[2] += orig[1] != repair[1]
        # A nonvacuous binder. Local denial conflicts with the pooled
        # positive might update exactly when p is nonempty and proper.
        hit = ("atom", {(w, 0, 0) for w in p}, "x", "x")
        probe = some("x", diamond(hit))
        pos, no, _ = run(probe, True)
        require(worlds(pos) & worlds(no) == (set(D) - p if p else set()), p)
        require(apply(probe, STATE, preserve=True, local_denial=True, guard=True)
                == run(probe, False), p)
    require(counts == [56, 9, 6], counts)
    print("Anaphoric FC, wide FC and changed embedded denials:", counts)


def check_ordinary():
    """Test (113) with total predicates, including overlapping contributions."""
    tables = list(subsets(product(D, D)))
    changed = lost = overlap = 0
    for p, q in product(tables, repeat=2):
        def atom(t, i):
            return ("atom", {(w, a, a) for w, a in t}, i, i)
        a, b = atom(p, "y"), atom(q, "y")
        premise = neg(some("y", neg(("modal", a, b))))
        conclusion = ("and", some("y", a), some("z", atom(q, "z")))
        exclusive = ("and", some("y", a),
                     some("z", ("and", neg(atom(p, "z")), atom(q, "z"))))
        covered = {w for w in D if all((w, i) in p | q for i in D)}
        printed = covered if p and q else set()
        local = covered & worlds(p) & worlds(q)
        require(worlds(run(premise, False)[0]) == printed, p, q)
        require(worlds(run(premise, True)[0]) == local, p, q)
        require(worlds(apply(premise, STATE, preserve=True, local_denial=True,
                             guard=True)[0]) == local, p, q)
        shared = worlds(p) & worlds(q)
        for mode in (False, True):
            require(worlds(run(conclusion, mode)[0]) == shared, p, q)
            require(worlds(run(exclusive, mode)[0]) == worlds(p) & worlds(q - p), p, q)
        changed += printed != local
        lost += bool(printed) and not shared
        overlap += bool(local - worlds(q - p))
    require((changed, lost, overlap) == (46, 10, 87), changed, lost, overlap)
    print("Ordinary: changed premise, no joint witness, lacks exclusive witness:",
          changed, lost, overlap)


def matrix(read, students):
    """One row per pair and a dummy only for each nonreader."""
    return read | {(w, a, None) for w, a in product(D, students)
                   if not any((w, a, d) in read for d in D)}


def plural(read, report, students=D):
    rows = matrix(read, students)
    return {w for w in D if any((w, a, None) in rows for a in students)
            and any(v == w and d is not None for v, a, d in rows)
            and all((v, a, d) in report for v, a, d in rows if v == w and d is not None)}


def collision():
    # Equal row and column sums. Only the diagonal is reported.
    r = {(0, 0, 0), (0, 1, 1)}
    t = {(0, 0, 1), (0, 1, 0)}
    def signatures(pairs):
        return [sorted(row[i] for row in pairs) for i in (1, 2)]
    require(signatures(r) == signatures(t), r, t)
    students = (0, 1, 2)
    require(plural(r, r, students) == {0} and not plural(t, r, students), r, t)


def check_all():
    tables = list(subsets(product(D, D, D)))
    accepted = mismatch = fixed = 0
    for read, report in product(tables, repeat=2):
        expected_joint = {w for w in D if any(all((w, a, d) not in read for d in D)
                          for a in D)} & {w for w, _, _ in read & report}
        expected = expected_joint - {w for w, _, _ in read - report}
        premise, joint = formulas(read, report, "z")
        actual = run(premise, True)[0]
        result = run(joint, True)[0]
        require(worlds(actual) == expected and worlds(result) == expected_joint, read, report)
        require(worlds(actual) <= worlds(result), read, report)
        require(plural(read, report) == expected, read, report)
        for f in (premise, joint):
            require(apply(f, STATE, preserve=True, local_denial=True, guard=True)
                    == run(f, True), read, report, f)
        accepted += bool(actual)
        mismatch += bool(actual) and result != actual
        fixed += actual == STATE
    require(accepted == mismatch == 18880 and fixed == 1600, accepted, mismatch)
    print("65536 tables: nonempty, nonempty with unequal assignments, fixed:", accepted, mismatch, fixed)


if __name__ == "__main__":
    check_predictions()
    check_ordinary()
    collision()
    check_all()

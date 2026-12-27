"""Sharpness and ablations for the reset threshold. Uses no external packages."""
from itertools import combinations, islice, product
from bilateral import apply
from ternary_xiii import MODES, atom, history, conj, neg, either


def raw_hit(rows, tests):
    """The selected rows are partial assignments in one world."""
    cols = list(map(dict, rows))
    seen = False
    for name, yes in tests:
        pos = [i for i, g in enumerate(cols) if g.get(name) in yes]
        for j, g in enumerate(cols):
            if name in g and g[name] not in yes:
                seen = True
                if not any(p <= rows[j] and any(p <= rows[i] for i in pos) for p in rows):
                    return False
    return seen


def gaps():
    # One row has two denials. Each needs its own parent and positive witness.
    x = frozenset(dict(a=0, b=1, x=0, y=0).items())
    a, b = frozenset({("a", 0)}), frozenset({("b", 1)})
    rows = [x, a, b, a | {("x", 1)}, b | {("y", 1)}]
    for size, data, tests in ((3, rows[:2]+rows[3:4], [("x", {1})]),
                              (5, rows, [("x", {1}), ("y", {1})])):
        for t in range(size+1):
            for sub in combinations(data, t):
                if raw_hit(sub, tests) != (t == size):
                    raise AssertionError((size, sub))
    print("sharp core examples", 3, 5)


def edges(n):
    return [tuple(sorted([i, (i-1) % n], key=lambda j: j % 2)) for i in range(n)]


def single_history(n):
    yield from islice(history(n), 3)
    station = atom("s", [0])
    pieces = []
    for k in range(3):
        case = ("atom", {(0, *pair) for i, pair in enumerate(edges(n)) if i % 3 == k}, "a", "b")
        pieces.append(conj(case, atom("x", [k])))
    body = conj(station, either(pieces[0], either(pieces[1], pieces[2])))
    yield either(neg(station), ("some", "x", range(n), body))


def expected(n):
    records = [(0, frozenset(dict(s=0, a=a, b=b, x=i % 3).items()))
               for i, (a, b) in enumerate(edges(n))]
    records.extend((0, frozenset({("s", 1+j % 2), ("ab"[j % 2], j)})) for j in range(n))
    return records + [(1, frozenset({("s", 0)}))]


def tests():
    # The fourth individual satisfies all three predicates. They are
    # mutually exclusive only on the three selected resolved profiles.
    return [("x", {k, 3}) for k in range(3)]


def formula(n, reset):
    def might(p):
        return "might", p
    boxes = [neg(might(neg(atom(name, values)))) for name, values in tests()]
    b = neg(conj(conj(*boxes[:2]), boxes[2]))
    for key in reversed(reset):
        b = conj(("some", key, range(n), atom(key, [0], (0, 1))), b)
    open_day = atom("z", range(n))
    return ("some", "z", range(n), conj(might(b), conj(might(open_day), might(neg(open_day)))))


def coded(records, codes):
    return [(w, frozenset([(k, v) for k, v in g if k != "s"] +
                          list(zip(("u", "v"), codes[dict(g)["s"]])))) for w, g in records]


def semantic(n):
    ref = expected(n)
    trials = 0
    for mode in MODES:
        s = {(0, frozenset()), (1, frozenset())}
        for cmd in single_history(n):
            s, no, gap = apply(cmd, s, **mode)
            if no or gap:
                raise AssertionError((mode, cmd, no, gap))
        if s != set(ref):
            raise AssertionError("independent history")
        for drop in [None]+ref:
            team = s - {drop}
            pos, no, gap = apply(formula(n, ["s"]), team, **mode)
            hit = mode.get("separate") and drop is None
            good = drop != ref[-1] and not hit
            lift = {(w, g | {("z", i)}) for w, g in team for i in range(n)}
            if pos != (lift if good else set()) or (drop is None and (gap or no != (team if hit else set()))):
                raise AssertionError((mode, drop))
            trials += 1
        for keys in ([], ["u"], ["v"], ["u", "v"], ["v", "u"]):
            team = set(coded(ref, [(0, 0), (0, 1), (1, 0)]))
            pos, no, gap = apply(formula(n, keys), team, **mode)
            hit = mode.get("separate") and len(keys) == 2
            lift = {(w, g | {("z", i)}) for w, g in team for i in range(n)}
            if pos != (set() if hit else lift) or gap or no != (team if hit else set()):
                raise AssertionError((mode, keys))
            trials += 1
    print(n, "stations", trials, "full interpreter comparisons")


def masks(n):
    data = [g - {("s", dict(g)["s"])} for _, g in expected(n)[:-1]]
    for size in range(len(data)+1):
        for sub in combinations(data, size):
            if raw_hit(sub, tests()) != (size == len(data)):
                raise AssertionError(sub)
    print(2**len(data), "main-world subteams")


def clipped():
    # Every relation on {0,1,2,3}, with 0 dummy and 3 out of range.
    count = 0
    for mask in range(1 << 16):
        r = {(i, j) for i, j in product(range(4), repeat=2) if mask >> (4*i+j) & 1}
        cut = {(i, j) for i, j in r if i < 3 and j < 3} | {(i, 0) for i, _ in r if i < 3}
        for sel in (set(), {1}, {2}, {1, 2}):
            def miss(rel):
                return {i for i in sel if not any(a == i or (a in sel and b == i) for a, b in rel)}
            if miss(r) != miss(cut):
                raise AssertionError((mask, sel))
            count += 1
    print(count, "relation-selection clipping cases")


if __name__ == "__main__":
    gaps()
    masks(6)
    semantic(6)
    clipped()

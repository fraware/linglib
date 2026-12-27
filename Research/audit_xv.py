"""Finite cross-checks for the Phase XV semantic comparisons. Python 3.10+."""
from itertools import combinations, product

ALL = 7
UNITS = (1, 2, 4)


def powerset(xs):
    items = tuple(xs)
    for n in range(len(items) + 1):
        yield from combinations(items, n)


def union(masks):
    result = 0
    for m in masks:
        result |= m
    return result


def viable(profiles):
    """Test existence of a viable core using only non-covering pairs."""
    live = set(profiles) - {ALL}
    while True:
        keep = {x for x in live if union(y for y in live if (x | y) != ALL) == ALL
                and x != 0}
        # A zero profile cannot help any other profile. Removing it preserves
        # existence of a nonempty viable set, even if it is itself supported.
        if keep == live:
            return bool(live)
        live = keep


def wins(rows, policy):
    """Rows are (set of provenance tags, resolved predicate mask or None)."""
    def le(a, b):
        return a[0] <= b[0] and (a[1] is None or a[1] == b[1])

    hit = False
    for x in rows:
        mask = x[1]
        if policy == 'strict':
            denied = 0 if mask is None else ALL ^ mask
        elif policy == 'absent':
            denied = ALL ^ (mask or 0)
        elif policy == 'unsupported':
            denied = ALL ^ union(y[1] or 0 for y in rows if le(x, y))
        else:
            raise ValueError(policy)
        if denied:
            hit = True
            support = union(y[1] or 0 for a in rows if le(a, x)
                            for y in rows if le(a, y))
            if denied & ~support:
                return False
    return hit


def ring(labels):
    n = len(labels)
    return ([(frozenset({i}), None) for i in range(n)] +
            [(frozenset({i, (i - 1) % n}), label) for i, label in enumerate(labels)])


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    systems = list(powerset(range(8)))
    for p in systems:
        assert viable(p) == set(UNITS).issubset(p)
    print(len(systems), 'profile systems,', sum(map(viable, systems)), 'viable')

    for n in (3, 6):
        rows = ring(UNITS * (n // 3))
        for sub in powerset(rows):
            assert wins(sub, 'strict') == (len(sub) == 2*n)
            assert not wins(sub, 'absent')
            assert not wins(sub, 'unsupported')
        print(4**n, 'ring restrictions under all three policies')

    # Direct assignment comparison against the cyclic support equation.
    count = 0
    for labels in product(range(8), repeat=4):
        target = any(m != ALL for m in labels) and all(
            (labels[i-1] | labels[i] | labels[(i+1) % 4]) == ALL for i in range(4))
        assert wins(ring(labels), 'strict') == target
        count += 1
    print(count, 'four-station labelings')

    star = [(frozenset(), None)] + [(frozenset(), m) for m in UNITS]
    for policy in ('absent', 'unsupported'):
        for sub in powerset(star):
            assert wins(sub, policy) == (len(sub) == 4)
    control = [(frozenset(), None), (frozenset(), ALL)]
    assert [wins(control, p) for p in ('strict', 'absent', 'unsupported')] == [
        False, True, False]
    print('two sharp stars and control passed')


if __name__ == '__main__':
    check()

"""Cross-check profile deletion, local policies, and a two-field schedule."""
from itertools import product


def bits(code):
    while code:
        bit = code & -code
        yield bit.bit_length() - 1
        code ^= bit


def prune(lexicon, full, allowed=None):
    """Greatest surviving set. 'allowed' records acceptable proper unions."""
    live = set(bits(lexicon)) - {full}
    while live:
        if allowed is None:
            def supports(p):
                return join(q for q in live if (p | q) != full) == full
        else:
            masks = [u for u in bits(allowed) if u != full and
                     join(p for p in live if p & ~u == 0) == u]

            def supports(p):
                return join(u for u in masks if p & ~u == 0) == full
        remove = {p for p in live if not supports(p)}
        if not remove:
            return True
        live -= remove
    return False


def join(values):
    result = 0
    for v in values:
        result |= v
    return result


def direct(full, allowed):
    """Enumerate all candidate sets and all their nonempty subfamilies.
    Close the successful candidates upward under addition of lexical types.
    No fixed-point deletion or shared-negative test is used here.
    """
    size = 1 << (full + 1)
    unions = [0] * size
    winners = bytearray(size)
    for d in range(1, 1 << full):
        unions[d] = unions[d & (d-1)] | ((d & -d).bit_length()-1)
        if unions[d] != full:
            continue
        supplied = [0] * full
        group = d
        while group:
            u = unions[group]
            if (allowed >> u) & 1:
                for p in bits(group):
                    supplied[p] |= u
            group = (group-1) & d
        winners[d] = all(supplied[p] == full for p in bits(d))
    for p in range(full+1):
        for d in range(size):
            if d & (1 << p):
                winners[d] |= winners[d ^ (1 << p)]
    return winners


def schedule(n):
    """Two workshops per room and two per time slot, in a single cycle.
    Instructors 0,1,2 each teach just one subject. None marks a blank.
    """
    if n < 6 or n % 6:
        raise ValueError('expected a positive multiple of six')
    slots = n // 2
    for room in range(slots):
        yield room, None, None
        yield None, room, None
        for offset in range(2):
            yield room, (room+offset) % slots, (2*room+offset) % 3


def wins(team):
    def extends(a, x):
        return all(i is None or i == j for i, j in zip(a, x))

    sources = {}
    for a in team:
        sources[a] = {y[2] for y in team if extends(a, y) and y[2] is not None}
    hit = False
    for x in team:
        if x[2] is None:
            continue
        hit = True
        for k in range(3):
            if k != x[2] and not any(extends(a, x) and k in sources[a] for a in team):
                return False
    return hit


def split_test():
    """Pointwise existential selector equivalence for all two-clause CNFs on two variables."""
    count = 0
    for pos, neg, a, b in product(range(4), repeat=4):
        for p in range(4):
            def mixed(i, j):
                return bool((i & p) | (j & ~p))

            def split(i, j, choice):
                return bool(choice or (i & p)) and bool(not choice or (j & ~p))

            assert (mixed(pos, neg) and mixed(a, b)) == any(
                split(pos, neg, x) and split(a, b, y) for x, y in product(range(2), repeat=2))
            count += 1
    print(count, 'CNF and assignment pairs')


def check():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for full in (7, 15):
        answers = direct(full, (1 << full)-1)
        for d, answer in enumerate(answers):
            assert answer == prune(d, full), d
        print(len(answers), 'lexicons,', sum(answers), 'unbounded')
    # No three profiles in this four-profile example are necessary for
    # a set cover. All four are necessary for a viable family.
    square = sum(1 << p for p in (3, 5, 10, 12))
    assert prune(square, 15) and all(not prune(square ^ (1 << p), 15) for p in bits(square))
    for allowed in range(128):
        for d, answer in enumerate(direct(7, allowed)):
            assert answer == prune(d, 7, allowed), (d, allowed)
    print(128*256, 'policy and lexicon pairs')
    rows = list(schedule(6))
    assert len(set(rows)) == 12
    for d in range(4096):
        assert wins([rows[i] for i in bits(d)]) == (d == 4095)
    print(4096, 'schedule restrictions')
    split_test()


if __name__ == '__main__':
    check()

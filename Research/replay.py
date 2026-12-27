"""Finite audit of the bilateral semantics. Python 3.10+, standard library only.

One world, two individuals and three referents. None denotes an unassigned
variable. Evaluate both signs directly, computing unknown by subsistence.
"""
from itertools import product

E = (0, 1)
F, U, T = -1, 0, 1


def require(ok, *case):
    if not ok:
        raise AssertionError(case)


def below(p, q, *, weak=False):
    return all(a is None or (b is not None if weak else a == b)
               for a, b in zip(p, q, strict=True))


def down(s, t, *, weak=False):
    return {p for p in s if any(below(p, q, weak=weak) for q in t)}


def rows(s, pos, neg):
    return {T: pos, F: neg, U: s - down(s, pos) - down(s, neg)}


def atom(test):
    def run(s):
        return rows(s, {p for p in s if test(p) == T},
                    {p for p in s if test(p) == F})
    return run


def assign(s, x):
    return {p[:x] + (i,) + p[x + 1:] for p in s for i in E}


def exists(x, scope, *, weak=False):
    def run(s):
        result = scope(assign(s, x))
        negative = down(s, result[F], weak=weak) - down(s, result[T], weak=weak)
        return rows(s, result[T], negative)
    return run


def lift(op, left, right):
    def run(s):
        out = {v: set() for v in (F, U, T)}
        for i, t in left(s).items():
            for j, u in right(t).items():
                out[op(i, j)].update(u)
        return rows(s, out[T], out[F])
    return run


def gap(s, y):
    defined = {p for p in s if p[y] is not None}
    return down(s, defined) - defined


def witness():
    root = {(None, None, None)}
    reset = exists(0, atom(lambda p: T if p[0] is not None else U))
    test = atom(lambda p: U if p[0] is None else T if p[0] == 0 else F)
    relation = atom(lambda p: U if None in p[:2] else T if p[0] == p[1] == 1 else F)
    branch = exists(1, relation)
    split = lift(max, test, branch)
    s = root
    for step, expected in [
        (reset, {(0, None, None), (1, None, None)}),
        (split, {(0, None, None), (1, 1, None)}),
        (reset, {(i, j, None) for i in E for j in (None, 1)}),
    ]:
        out = step(s)
        require(not out[U] and out[T] == expected, s, out)
        s = out[T]
    probe = exists(2, atom(lambda p: U if None in p[1:] else F))
    require(probe(s)[F] == s, s)
    require(gap(s, 1) == {(i, None, None) for i in E}, s)
    # Negative control. A fresh third index retains the split.
    fresh = exists(2, atom(lambda p: T if p[2] is not None else U))
    t = fresh(split(reset(root)[T])[T])[T]
    require(all(not gap(t, i) for i in range(3)), t)
    for values in product((F, T), repeat=2):
        test_y = atom(lambda p: U if p[1] is None else values[p[1]])
        require(not test_y(s)[U] and test_y(t)[U], values)
    # Both binders fresh. Compare surviving worlds on the same input.
    first = reset(root)[T]
    rel = atom(lambda p: U if None in p[:2] else T if p[0] == p[1] == 1 else F)
    require(exists(1, rel)(first)[F] == {(0, None, None)}, first)
    require(not world_denial(first, 1, rel), first)
    print("Rebinding, all four unary probes, fresh control and world contrast passed")


def world_denial(s, x, scope):
    """Equation (45) at one world. A sign reaches the world iff its set is nonempty."""
    signs = scope(assign(s, x))
    return s if signs[F] and not signs[T] else set()


def exhaustive():
    points = tuple(product((None, *E), (None, *E), (None,)))
    counts = [0, 0, 0]
    for mask in range(1 << len(points)):
        s = {p for k, p in enumerate(points) if mask & (1 << k)}
        for x, y in ((0, 1), (1, 0)):
            exposed = any(p[y] is None and q[y] is not None and
                          below(p[:x] + p[x+1:], q[:x] + q[x+1:])
                          for p in s for q in s)
            require(bool(gap(assign(s, x), y)) == exposed, s, x)
        for mode in range(3):
            stable = all(p[1] == q[1] for p in s for q in s if mode == 2 or below(p, q, weak=bool(mode)))
            correct = True
            for table in product((F, T), repeat=4):
                def interpret(p):
                    return U if None in p[1:] else table[2 * p[2] + p[1]]
                actual = (world_denial(s, 2, atom(interpret)) if mode == 2
                          else exists(2, atom(interpret), weak=bool(mode))(s)[F])
                expected = {p for p in s if p[1] is not None
                            and all(table[2 * i + p[1]] == F for i in E)}
                correct &= actual == expected
            require(correct == stable, s, mode)
            counts[mode] += correct
    require(counts == [104, 28, 22], counts)
    print("512 states, 1024 assignment checks, 24576 relation checks. Valid states:", counts)


def closed_scope():
    """Compare negative outputs evaluated jointly and one candidate at a time.

    Encode each possibility by (subject, object). Only the intermediate
    candidates have an undefined object. All relations and all subject
    extensions on nonempty domains up to size three are included.
    """
    for size in (1, 2, 3):
        universe = range(size)
        cases = mixed = 0
        for mask in range(1 << size):
            subjects = {a for a in universe if mask & (1 << a)}
            inputs = {(a, None) for a in subjects}
            scope = set(product(subjects, universe))
            for table in range(1 << (size * size)):
                pos = {(a, d) for a, d in scope if table & (1 << (size * a + d))}
                neg = scope - pos
                local = down(inputs, neg) - down(inputs, pos)
                domains = down(inputs, neg, weak=True) - down(inputs, pos, weak=True)
                worlds = inputs if neg and not pos else set()
                singletons = {p for p in inputs if any(below(p, q) for q in neg)
                              and not any(below(p, q) for q in pos)}
                no_object = {a for a in subjects if not (table >> (size * a)) % (1 << size)}
                require(local == singletons == {(a, None) for a in no_object}, mask, table)
                require(domains == worlds == (inputs if no_object == subjects else set()),
                        mask, table)
                require((local != worlds) == (bool(no_object) and no_object < subjects),
                        mask, table)
                cases += 1
                mixed += local != worlds
        require((cases, mixed) == {1: (4, 0), 2: (64, 6), 3: (4096, 504)}[size], size, cases, mixed)
        print(f"Size {size}: {cases} closed models, {mixed} disagreements")


if __name__ == "__main__":
    witness()
    exhaustive()
    closed_scope()

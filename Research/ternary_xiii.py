"""A fresh, separated history using exactly three seed values in one world."""
from itertools import product
from bilateral import apply
from reach_x import either, neg

MODES = (dict(preserve=True, native=True), dict(preserve=True),
         dict(preserve=True, separate=True, local_denial=True))


def atom(x, values, worlds=(0,)):
    return "atom", {(w, i, i) for w in worlds for i in values}, x, x


def conj(a, b):
    return "and", a, b


def history(n):
    if n < 6 or n % 6:
        raise ValueError("use a positive multiple of six")
    d = range(n)
    seed = atom("s", range(3))
    start = ("some", "s", d, either(seed, atom("s", [0], [1])))
    station = atom("s", [0])
    edges = [tuple(sorted([i, (i-1) % n], key=lambda j: j % 2)) for i in d]

    def at(indices):
        return "atom", {(0, *edges[i]) for i in indices}, "a", "b"

    def field(name, active, body):
        return either(neg(active), ("some", name, d, conj(active, body)))

    yield start
    yield field("a", atom("s", [0, 1]), atom("a", range(0, n, 2)))
    yield field("b", atom("s", [0, 2]), either(
        conj(station, at(d)), conj(atom("s", [2]), atom("b", range(1, n, 2)))))
    for k in range(3):
        outgoing = at(range(k, n, 3))
        incoming = at(range((k+1) % 3, n, 3))
        yield field(k, conj(station, either(outgoing, incoming)),
                    either(conj(outgoing, atom(k, [0])), conj(incoming, atom(k, [1]))))


def rows(n):
    vertices, links = [], []
    for i in range(n):
        j = (i-1) % n
        tag = lambda r: ("ab"[r % 2], r)
        vertices.append((0, frozenset({("s", 0), tag(i), tag(j), (i % 3, 0), (j % 3, 1)})))
        links.append((0, frozenset({("s", 1+i % 2), tag(i)})))
    return vertices + links + [(1, frozenset({("s", 0)}))]


def query(n, reset):
    def might(p):
        return "might", p
    boxes = [neg(might(neg(atom(k, [1])))) for k in range(3)]
    test = neg(conj(conj(*boxes[:2]), boxes[2]))
    if reset:
        test = conj(("some", "s", range(n), atom("s", [0], (0, 1))), test)
    opened = atom("z", range(n))
    return ("some", "z", range(n), conj(might(test), conj(might(opened), might(neg(opened)))))


def run(n):
    expected = rows(n)
    full = set(expected)
    for mode in MODES:
        s = {(0, frozenset()), (1, frozenset())}
        for step, cmd in enumerate(history(n)):
            s, no, gap = apply(cmd, s, **mode)
            if no or gap:
                raise AssertionError((step, mode, no, gap))
        if s != full:
            raise AssertionError((mode, s ^ full))
        for reset, remove in product((False, True), [None] + expected):
            t = full - {remove}
            pos, no, gap = apply(query(n, reset), t, **mode)
            hit = reset and mode.get("separate") and remove is None
            good = remove != expected[-1] and not hit
            lift = {(w, g | {("z", i)}) for w, g in t for i in range(n)}
            if pos != (lift if good else set()) or (remove is None and (gap or no != (t if hit else set()))):
                raise AssertionError((mode, reset, remove))
    print(n, "stations", 6 * (len(full)+1), "sentence evaluations")


def distinguish():
    # A missing witness at x=1 matters in the native clause even though
    # another origin succeeds in the same world.
    a, b = [(0, frozenset({("x", i)})) for i in range(2)]
    f = ("some", "z", range(2), atom("x", [0]))
    denials = [apply(f, {a, b}, **mode)[1] for mode in MODES]
    if denials != [{b}, set(), {b}]:
        raise AssertionError(denials)


if __name__ == "__main__":
    distinguish()
    run(6)

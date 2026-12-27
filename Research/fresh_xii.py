"""Generate a ring by a fixed fresh program, then forget the index in a test."""
from mutual_xi import signs
from partial_ix import make
from reach_x import either


def generate(n, revised, preserve, modal=False):
    # Even seeds name stations and odd seeds name outgoing segments.
    domain = range(2*n)
    main = {(0, i, i) for i in domain}
    live = ("atom", main | {(1, 0, 0)}, "seed", "seed")
    program = [("some", "seed", domain, live)]
    for tag in (True, False):
        for k in range(3):
            key = f"t{k}" if tag else k
            graph = set()
            for s in domain:
                i, odd = divmod(s, 2)
                if i % 3 == k and (tag or not odd):
                    graph.add((0, s, i if tag else 0))
                prev = (i-1) % n
                if not odd and prev % 3 == k:
                    graph.add((0, s, prev if tag else 1))
            defined = {s for _, s, _ in graph}
            skip = ("atom", {(0, s, s) for s in domain if s not in defined}
                    | {(1, 0, 0)}, "seed", "seed")
            fill = ("some", key, domain, ("atom", graph, "seed", key))
            program.append(("modal", skip, fill) if modal else either(skip, fill))
    state = {(0, frozenset()), (1, frozenset())}
    for cmd in program:
        state, neg, gap = signs(cmd, state, revised, preserve)
        if neg or gap or len(state) != 2*n+1:
            raise AssertionError((cmd, neg, gap))
    return sorted(state, key=lambda p: (p[0], dict(p[1])["seed"]))


def check(n, exhaustive):
    v, e, b = make(n, False)
    rows = generate(n, False, True)
    modes = [(False, True), (False, False), (True, True)]
    for rev, preserve in modes:
        if any(rows != generate(n, rev, preserve, mode) for mode in (False, True)):
            raise AssertionError("history mismatch")
    if [(w, g-{("seed", i)}) for i, (w, g) in enumerate(rows[:-1])] != [
            p for pair in zip(v, e) for p in pair] or rows[-1] != (1, frozenset({("seed", 0)})):
        raise AssertionError("coding mismatch")
    domain = range(2*n)
    reset = ("some", "seed", domain, ("atom", {(0, 0, 0), (1, 0, 0)}, "seed", "seed"))
    def query(test):
        z = "z"
        opened = ("atom", {(0, j, j) for j in domain}, z, z)
        scope = ("and", test, ("and", ("might", opened), ("might", ("not", opened))))
        return ("some", z, domain, scope)
    f = query(("might", ("and", reset, b)))
    full = (1 << len(rows))-1
    masks = range(full+1) if exhaustive else [full]+[full ^ (1 << i) for i in range(len(rows))]
    for m in masks:
        t = {p for i, p in enumerate(rows) if m >> i & 1}
        lift = {(w, g | {("z", j)}) for w, g in t for j in domain}
        vertex = lambda i: bool(m >> (2*i) & 1)
        raw = rows[-1] in t and any(vertex(i) for i in range(n))
        for rev, preserve in modes:
            pos, neg, gap = signs(f, t, rev, preserve)
            want = raw and (not rev or m != full)
            if pos != (lift if want else set()):
                raise AssertionError((m, rev, preserve, "positive"))
            if m == full and (gap or neg != (t if rev else set())):
                raise AssertionError((m, rev, preserve, "exclusive"))
            if signs(query(("might", b)), t, rev, preserve)[0] != (lift if raw else set()):
                raise AssertionError("identity control")
    print(n, len(masks), "teams x 3 modes x 2 treatments")


if __name__ == "__main__":
    check(3, True)
    check(6, False)

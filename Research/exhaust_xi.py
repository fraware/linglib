"""Cross-check generation, fixed SAT compilation and subtree folding."""
from itertools import product
from bilateral import apply


def generate(rows, mode):
    domain = range(max(2, len(rows)))
    state = {(0, frozenset())}

    def update(f):
        nonlocal state
        state, _, failure = apply(f, state, preserve=mode != 2,
                                  local_denial=mode == 1, separate=mode == 1)
        if failure:
            raise AssertionError((rows, mode, f))

    def test(values):
        return ("atom", {(0, i, i) for i in values}, "seed", "seed")

    update(("some", "seed", domain, test(range(len(rows)))))
    for x in range(2):
        tab = {(0, i, r[x]) for i, r in enumerate(rows) if r[x] is not None}
        if not tab:
            continue
        write = ("some", x, domain, ("atom", tab, "seed", x))
        missing = {i for i, r in enumerate(rows) if r[x] is None}
        update(("modal", test(missing), write) if missing else write)
    update(("modal", ("static", {0}), ("some", "seed", domain, test([0]))))
    update(test([0]))
    target = {(0, frozenset([("seed", 0)] + [(j, x) for j, x in enumerate(r)
                                               if x is not None])) for r in rows}
    if state != target:
        raise AssertionError((rows, mode, state))


def generation():
    rows = list(product((None, 0, 1), repeat=2))
    for mask in range(1, 512):
        for mode in range(3):
            generate([r for i, r in enumerate(rows) if mask & (1 << i)], mode)
    return 511 * 3


def folding():
    # All rooted forests with parents ordered before children up to five nodes.
    count = 0
    for n in range(1, 6):
        for par in product(*(range(i+1) for i in range(n))):
            for bits in product(range(2), repeat=n):
                keys = {}
                for i in reversed(range(n)):
                    keys[i] = bits[i], frozenset(keys[j] for j in range(i+1, n) if par[j] == i)
                lookup, image = {}, {}
                for i in range(n):
                    parent = None if par[i] == i else image[par[i]]
                    if (parent, keys[i]) not in lookup:
                        lookup[parent, keys[i]] = next(j for j in range(n)
                            if (None if par[j] == j else par[j]) == parent and keys[j] == keys[i])
                    image[i] = lookup[parent, keys[i]]
                keep = set(image.values())
                for i in range(n):
                    children = {image[j] for j in range(n) if par[j] == i and j != i}
                    actual = {j for j in keep if par[j] == image[i] and j != image[i]}
                    if (children != actual or image[par[i]] != par[image[i]]
                            or bits[i] != bits[image[i]]):
                        raise AssertionError((par, bits, i))
                count += 1
    return count


def sat():
    # All nonempty families of nonempty monotone clauses on two variables.
    choices = [{1}, {2}, {1, 2}, {-1}, {-2}, {-1, -2}]
    total = 0
    for mask in range(1, 64):
        cs = [c for i, c in enumerate(choices) if mask & (1 << i)]
        literal = set().union(*cs)
        a = [("a", i) for i in range(len(cs))]
        b = [("b", i) for i in range(len(cs))]
        rows = list(literal) + a + b
        def padded(targets, arcs):
            return arcs | {(r, None) for r in rows if r not in targets}
        ab = padded(a, set(zip(b, a)))
        ba = padded(b, set(zip(a[1:] + a[:1], b)))
        def relation(sign):
            return padded({a[i] for i, c in enumerate(cs) if min(c)*sign > 0},
                          {(x, a[i]) for i, c in enumerate(cs) for x in c if sign*x > 0})
        pr, nr = relation(1), relation(-1)
        opp = {(x, -x) for x in literal if x > 0}
        def miss(s, edges):
            return s - {j for j, _ in edges} - {i for j, i in edges if j in s}
        found = False
        for bits in product((False, True), repeat=len(rows)):
            s = {i for i, v in zip(rows, bits) if v}
            ok = a[0] in s and not (miss(s, ab) or miss(s, ba) or miss(s, pr)
                                      or miss(miss(s, opp), nr))
            direct = all(i in s for i in a+b) and all(
                any(x in s and (x > 0 or -x not in s) for x in c) for c in cs)
            if ok != direct:
                raise AssertionError((cs, s))
            found |= ok
            total += 1
        if found != any(all(any(val[abs(x)-1] == (x > 0) for x in c) for c in cs)
                        for val in product((False, True), repeat=2)):
            raise AssertionError(cs)
    return total


if __name__ == "__main__":
    print(generation(), "histories", folding(), "forests", sat(), "SAT subteams")

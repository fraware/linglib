"""Binder-free obstruction. Check independently with the full interpreter."""
from bilateral import apply


def make(n, domain_tags):
    if n < 3 or n % 3:
        raise ValueError("use a positive multiple of three")

    def tag(i):
        return (f"t{i}", 1) if domain_tags else (f"t{i % 3}", i)

    def point(*items):
        return 0, frozenset(items)

    full = [point(tag(i), tag((i-1) % n), (i % 3, 0), ((i-1) % 3, 1))
            for i in range(n)]
    bridges = [point(tag(i)) for i in range(n)]
    atoms = [("atom", {(0, 1, 1)}, i, i) for i in range(3)]
    boxes = [("not", ("might", ("not", atom))) for atom in atoms]
    formula = ("not", ("and", ("and", boxes[0], boxes[1]), boxes[2]))
    return full, bridges, formula


def check(n, domain_tags):
    full, bridges, f = make(n, domain_tags)
    rows = full + bridges
    count = 0
    for mask in range(1 << len(rows)):
        s = {p for i, p in enumerate(rows) if mask & (1 << i)}
        raw = apply(f, s, preserve=not domain_tags)[0]
        revised = apply(f, s, preserve=True, local_denial=True, separate=True)[0]
        expected = any(p in s for p in full)
        defect = any(p in s and (bridges[i] not in s or full[(i+1) % n] not in s)
                     for i, p in enumerate(full))
        if (raw != (s if expected else set()) or revised != (s if defect else set())
                or (raw != revised) != (s == set(rows))):
            raise AssertionError((n, domain_tags, mask, raw, revised, defect))
        count += 1
    return count


if __name__ == "__main__":
    print(sum(check(n, mode) for n in (3, 6) for mode in (False, True)),
          "binder-free subteams passed")

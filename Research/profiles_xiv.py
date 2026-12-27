"""Cross-check the five-point bound over two-parent, four-child frames.

Minimal points have no negative test. This is necessary on every winning
team. Test every parent profile with at most two gaps and every persistent
child profile. Repetitions of a child type can be collapsed here; the test
instead uses ordered children and includes all such repetitions.
"""
from itertools import combinations, product


def profiles():
    signs = list(product((-1, 0, 1), repeat=3))
    roots = [r for r in signs if -1 not in r and r.count(0) <= 2]
    shapes = [(1, 1, 2, 3), (1, 2, 3, 3), (1, 1, 2, 2)]
    checked = wins = 0
    largest = 0
    for parents, shape in product(product(roots, repeat=2), shapes):
        domains = [[s for s in signs if all(
            all(a == 0 or a == b for a, b in zip(r, s))
            for i, r in enumerate(parents) if mask >> i & 1)]
            for mask in shape]
        for children in product(*domains):
            checked += 1
            if not any(-1 in c for c in children):
                continue
            def hit(selected):
                found = False
                active = [j-2 for j in selected if j >= 2]
                kept = sum(1 << j for j in selected if j < 2)
                for j in active:
                    for k, sign in enumerate(children[j]):
                        if sign == -1:
                            found = True
                            if not any(shape[j] & shape[l] & kept and children[l][k] == 1
                                       for l in active):
                                return False
                return found
            if hit(range(6)):
                wins += 1
                size = next(i for i in range(3, 7) if any(hit(t) for t in combinations(range(6), i)))
                if size > 5:
                    raise AssertionError((parents, shape, children))
                largest = max(size, largest)
    if largest != 5:
        raise AssertionError("missed sharp example")
    print(checked, "labelled frames", wins, "successful", largest, "largest minimum")


if __name__ == "__main__":
    profiles()

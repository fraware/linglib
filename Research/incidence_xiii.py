"""Enumerate the actual post-reset partial order, independently of the colour proof."""
from ternary_xiii import rows


def check(n, keep):
    points = rows(n)
    if not keep:
        points = [(w, g - {("s", dict(g)["s"])}) for w, g in points]
    parents = [{j for j, (v, h) in enumerate(points) if w == v and h <= g}
               for w, g in points]
    for i in range(n):
        actual = parents[i]
        want = {i} if keep else {i, n+i, n+((i-1) % n)}
        if actual != want:
            raise AssertionError((i, actual, want))
    if n > 6:
        return
    full = (1 << len(points))-1
    for mask in range(full+1):
        chosen = {i for i in range(len(points)) if mask >> i & 1}
        if 2*n not in chosen or not chosen.intersection(range(n)):
            continue
        exposed = False
        for role in range(3):
            yes = {i for i in chosen if dict(points[i][1]).get(role) == 1}
            no = {i for i in chosen if dict(points[i][1]).get(role) == 0}
            if any(not any(chosen & parents[i] & parents[j] for j in yes) for i in no):
                exposed = True
        if exposed != (keep or mask != full):
            raise AssertionError((keep, mask))
    print(full+1, "masks", "intact" if keep else "erased")


if __name__ == "__main__":
    for size in (6, 12, 18, 60):
        for intact in (False, True):
            check(size, intact)

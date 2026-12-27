"""Enumerate every reduced root with at most eight possible child types."""
from itertools import combinations


def check(labels, height):
    sizes = {}
    count = total = 0
    for level in range(1, height + 1):
        if len(sizes) > 8:
            raise ValueError("enumeration beyond verification budget")
        previous = sizes
        sizes = {(label, children): 1 + sum(previous[c] for c in children)
                 for label in range(labels)
                 for width in range(len(previous) + 1)
                 for children in combinations(previous, width)}
        new_count = labels * (1 << count)
        total = new_count + labels * ((1 << count) // 2) * total
        count = new_count
        if (len(sizes), sum(sizes.values())) != (count, total):
            raise AssertionError((labels, level))
        print(labels, level, count, total)


if __name__ == "__main__":
    check(1, 4)
    check(2, 3)
    check(3, 2)

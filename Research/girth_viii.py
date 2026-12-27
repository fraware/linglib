"""Cross-check shortest-cycle minima against enumeration on the 4×4 square."""
from collections import deque
from itertools import product


def minimum(team):
    """Minimum successful row count, or None if no nonempty subteam passes."""
    graph = {x: [] for x, y in team if x == y}
    for x, y in team:
        if x != y and x in graph and y in graph:
            graph[y].append(x)
    best = None
    for start in graph:
        queue = deque([(start, 0)])
        seen = {start}
        while queue:
            node, dist = queue.popleft()
            for nxt in graph[node]:
                if nxt == start:
                    size = 2 * (dist + 1)
                    best = size if best is None else min(best, size)
                elif nxt not in seen:
                    seen.add(nxt)
                    queue.append((nxt, dist + 1))
    return best


def check(n):
    rows = list(product(range(n), repeat=2))
    minima = []
    # Every proper subset omits at least one row. Dynamic programming over
    # one-row deletions covers all subteams independently of graph search.
    for mask in range(1 << len(rows)):
        team = {(x, y) for i, (x, y) in enumerate(rows) if mask & (1 << i)}
        good = bool(team) and all(
            (x, x) in team and any(z != y and (z, y) in team for z in range(n))
            for x, y in team
        )
        candidates = [len(team)] if good else []
        for i in range(len(rows)):
            if mask & (1 << i):
                old = minima[mask ^ (1 << i)]
                if old is not None:
                    candidates.append(old)
        optimum = min(candidates, default=None)
        if minimum(team) != optimum:
            raise AssertionError((team, optimum, minimum(team)))
        minima.append(optimum)
    print(len(minima), "minimum-size comparisons passed")


if __name__ == "__main__":
    check(4)

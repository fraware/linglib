"""Check the record manipulation under the intended scope, before elicitation."""
from mutual_xi import signs, mixed
from reach_x import neg


def check():
    domain = range(3)
    available = ("might", neg(("atom", {(0, 0, 0)}, "x", "x")))
    schedule = mixed(("atom", {(0, i, i) for i in domain}, "z", "z"))
    cases = 0
    for unresolved in (False, True):
        rows = {(0, frozenset({("x", i), ("id", i)})) for i in (0, 1)}
        rows.add((1, frozenset({("id", 0)})))
        if unresolved:
            rows.add((0, frozenset({("id", 2)})))
        for key in (None, "id", "batch"):
            body = available
            if key:
                write = ("some", key, domain, ("atom", {(0, 0, 0), (1, 0, 0)}, key, key))
                body = ("might", ("and", write, available))
            f = ("some", "z", domain, ("and", body, schedule))
            for revised, preserve in ((False, True), (False, False), (True, True)):
                pos, no, gap = signs(f, rows, revised, preserve)
                blocked = revised and unresolved and key == "id"
                lift = {(w, g | {("z", i)}) for w, g in rows for i in domain}
                if pos != (set() if blocked else lift) or gap or no != (rows if blocked else set()):
                    raise AssertionError((unresolved, key, revised, preserve, pos, no, gap))
                cases += 1
    print(cases, "record scenarios")


if __name__ == "__main__":
    check()

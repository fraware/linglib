"""Small truth-table regression for the combined-complexity reduction."""
from itertools import product

from bilateral import apply
from phase_viii import formula, subsets


def neg(f):
    return ("not", f)


def bind(all_values, index, f):
    if all_values:
        return neg(("some", index, range(2), neg(f)))
    return ("some", index, range(2), f)


def compare():
    pairs = list(product(range(2), repeat=2))
    gate = formula(2)
    calls = 0
    for table in subsets(pairs):
        atom = ("atom", {(0, i, j) for i, j in table}, "a", "b")
        for a, b in product((False, True), repeat=2):
            truth = (all if a else any)((all if b else any)((i, j) in table for j in range(2))
                                        for i in range(2))
            sentence = bind(a, "a", bind(b, "b", atom))
            # Gate OR (NOT sentence)
            combined = neg(("and", neg(gate), sentence))
            found = False
            for team in subsets(pairs):
                s = {(0, frozenset({("x", x), ("y", y)})) for x, y in team}
                old = apply(combined, s, preserve=True)[0]
                new = apply(combined, s, preserve=True, local_denial=True, separate=True)[0]
                if bool(new) != (bool(team) and not truth):
                    raise AssertionError((team, table, a, b, truth))
                found |= bool(old) and not new
                calls += 1
            if found != truth:
                raise AssertionError((table, a, b, found, truth))
    return calls


if __name__ == "__main__":
    print(compare(), "quantified regression checks passed")

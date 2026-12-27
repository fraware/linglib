"""Finite audit of Elliott and Sudo (2025), (117) instantiated by (120).

Evaluate on pairs (world, assignment) through both signs, with the slots
(y, x, z). The second existential student binder is renamed to z. Undefined
is None. R and B are arbitrary student-object relations indexed by world.
The two Boolean switches are diagnostic interventions, separate from (45)
and (96). Run with Python 3.10+ and no third-party packages.
"""
from itertools import product
from replay import E, F, T, U, assign, atom, down, require


def worlds(points):
    return {p[0] for p in points}


def restrict(points, ws):
    return {p for p in points if p[0] in ws}


def test(table, subject):
    def evaluate(p):
        if None in (p[subject], p[2]):
            return U
        return T if (p[0], p[subject], p[2]) in table else F
    return atom(evaluate)


def evaluate(inputs, read, report, *, pointwise, local_gate):
    """Treat world as a fixed first coordinate. Both y and x are fresh."""
    students = assign(inputs, 1)
    scope = test(read, 1)(assign(students, 2))
    if pointwise:
        denied = down(students, scope[F]) - down(students, scope[T])
    else:
        denied = restrict(students, worlds(scope[F]) - worlds(scope[T]))
    # Negation reverses the signs. The printed domain-only test (Def. 3.3)
    # still fixes the world. The incoming assignments all define just y.
    missing = (students - down(students, denied) - down(students, scope[T])
               if pointwise else students - restrict(students, worlds(denied | scope[T])))
    rows = {T: denied, F: scope[T], U: missing}
    cells = {i: test(report, 1)(points) for i, points in rows.items()}
    first = set().union(*cells[T].values())
    second = set().union(*(row[T] for row in cells.values()))
    positive = worlds(first | second) if first and second else set()
    if local_gate:
        positive = worlds(first) & worlds(second)
    negative = worlds(cells[F][F])
    retained = positive - negative
    # (58), (117). Positive conjunction feeds the first output directly
    # into the second. Reusing the index y is tested independently.
    def rhs(subject):
        pairs = assign(assign(denied, subject), 2)
        return worlds(test(report, subject)(test(read, subject)(pairs)[T])[T])
    joint = rhs(3)
    require(joint == rhs(1), read, report, denied)
    return retained, joint


def check():
    triples = tuple(product(E, repeat=3))
    relations = [{p for i, p in enumerate(triples) if mask & (1 << i)}
                 for mask in range(1 << len(triples))]
    inputs = {(w, None, None, None) for w in E}
    for pointwise, local in product((False, True), repeat=2):
        passed = empty_joint = outside = 0
        for read, report in product(relations, repeat=2):
            retained, joint = evaluate(inputs, read, report, pointwise=pointwise, local_gate=local)
            unread = {w for w in E if any(not any((w, y, x) in read for x in E) for y in E)}
            first = unread if pointwise else set(E) - worlds(read)
            second = worlds(read & report)
            gate = first & second if local else (first | second if first and second else set())
            require(retained == gate - worlds(read - report), pointwise, local, read, report)
            require(joint == first & second, pointwise, local, read, report)
            passed += bool(retained)
            empty_joint += bool(retained and not joint)
            outside += bool(retained - joint)
        expected = {(False, False): (5600, 5600, 5600), (False, True): (0, 0, 0),
                    (True, False): (26000, 5808, 10400), (True, True): (18880, 0, 0)}
        require((passed, empty_joint, outside) == expected[pointwise, local], passed, empty_joint, outside)
        print(f"pointwise={pointwise} local_gate={local} models={len(relations)**2} "
              f"premise_nonempty={passed} empty_joint_given_premise={empty_joint} "
              f"premise_not_subset={outside}")


if __name__ == "__main__":
    check()

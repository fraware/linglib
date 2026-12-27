"""Generate counterbalanced pilot lists. No participants or simulated judgments.

Call with the path for a new CSV. Assign a participant to one study, list
and task. The first six columns are scheduling fields, not display text.
"""
import csv
from itertools import product
from pathlib import Path
import sys

# Singular and plural role, action, singular and plural object, response.
FRAMES = [
    ("student", "students", "read", "novel", "novels", "reviewed"),
    ("editor", "editors", "received", "manuscript", "manuscripts", "annotated"),
    ("curator", "curators", "examined", "painting", "paintings", "photographed"),
    ("technician", "technicians", "tested", "device", "devices", "labelled"),
    ("archivist", "archivists", "opened", "folder", "folders", "scanned"),
    ("critic", "critics", "watched", "film", "films", "reviewed"),
    ("inspector", "inspectors", "visited", "building", "buildings", "photographed"),
    ("researcher", "researchers", "read", "paper", "papers", "summarized"),
]
TASKS = {
    "split": ("target", "separate", "joint"),
    "books": ("target", "each", "some"),
    "reference": ("continuation",),
    "might": ("positive", "negative"),
}
NAMES = ("Alex", "Sam")


def article(noun):
    return ("an " if noun[0] in "aeiou" else "a ") + noun


def trial(study, task, frame, condition, flip):
    role, roles, verb, obj, objs, report = frame
    a, b = NAMES[::(-1 if flip else 1)]
    thing = article(obj)
    # Follow the negated-indefinite pattern of (116), with simple
    # past negation inflected by a separate base-form lookup.
    base = dict(zip([r[2] for r in FRAMES],
                    "read receive examine test open watch visit read".split()))[verb]
    target = f"Every {role} either didn't {base} {thing} or {report} it."
    if study == "reference":
        context = f"There are six {roles} in the group. Their assignments were confidential."
        lead = (f"One {role} did not {base} {thing}." if condition < 2 else
                f"Not every {role} {verb} {thing}.")
        continuation = ("They asked for an extension." if condition % 2 == 0 else
                        "The group asked for an extension.")
        return context, lead, continuation
    if study == "split":
        # Exactly two candidate records in each condition. Each participant
        # sees a single question type throughout.
        context = (f"{a} and {b} are the only {roles}. Exactly one record is correct. "
                   "Both records are possible. Assume the records are complete.")
        def record(who, number):
            if not who:
                return f"Neither person {verb} any {objs}."
            if len(who) == 2:
                return f"Both people {verb} {obj} {number} and {report} it."
            return (f"{who[0]} {verb} {obj} {number} and {report} it. "
                    f"The other person {verb} no {objs}.")
        pairs = [((), (a, b)), ((a,), (b,)), ((a, b), (a, b)), ((), ())]
        groups = list(pairs[condition])
        if flip:
            groups.reverse()
        records = [record(group, i) for i, group in enumerate(groups, 1)]
        # Distinguish the two records even under the no-reading control.
        records = [f"{s} Filed on {day}." for day, s in zip(("Monday", "Tuesday"), records)]
        lead = "Record A. " + records[0] + " Record B. " + records[1]
        q = {"target": target,
             "separate": (f"It is possible that someone {verb} no {objs}. "
                          f"It is also possible that someone {verb} {thing} and {report} it."),
             "joint": (f"It is possible that one person {verb} no {objs} and "
                       f"the other {verb} {thing} and {report} it.")}[task]
        return context, lead, q
    number = "2" if flip else "1"
    if study == "books":
        context = f"{a} and {b} are the only {roles}. The record is complete."
        actions = [f"{verb} {obj} {number} and {report} it",
                   f"{verb} two {objs}, numbered 1 and 2, and {report} both",
                   f"{verb} two {objs}, numbered 1 and 2, and {report} only {obj} {number}",
                   f"{verb} two {objs}, numbered 1 and 2, and {report} neither"]
        lead = f"{b} {verb} no {objs}. {a} {actions[condition]}."
        q = {"target": target,
             "each": f"Each person who {verb} any {objs} {report} every one of them.",
             "some": f"Each person who {verb} any {objs} {report} at least one of them."}[task]
        return context, lead, q
    context = f"{a} is the only {role}. The record is complete."
    actions = [f"{verb} no {objs}", f"{verb} two {objs}, numbered 1 and 2, and {report} neither",
               f"{verb} two {objs}, numbered 1 and 2, and {report} only {obj} {number}",
               f"{verb} two {objs}, numbered 1 and 2, and {report} both"]
    lead = f"{a} {actions[condition]}."
    prefix = "It is possible" if task == "positive" else "It is not possible"
    return context, lead, f"{prefix} that {a} {verb} {thing} and {report} it."


def generate():
    for study, tasks in TASKS.items():
        for task, group in product(tasks, range(8)):
            # Multiplication by x modulo x^3+x+1. Both g -> key and
            # g -> key XOR g permute the eight lists. This balances
            # condition and orientation by frame and serial position.
            key = (group << 1) ^ (11 if group >= 4 else 0)
            for position, base in enumerate((3, 5, 6, 0, 7, 2, 4, 1), 1):
                item = base ^ group
                condition = (item ^ key) % 4
                flip = (item ^ key) // 4
                yield (study, task, group, position, item, condition,
                       *trial(study, task, FRAMES[item], condition, flip))


def main(path):
    rows = list(generate())
    for study, tasks in TASKS.items():
        for task in tasks:
            cells = [r for r in rows if r[:2] == (study, task)]
            for key, index in product(range(8), [2, 3, 4]):
                block = [r for r in cells if r[index] == key + (index == 3)]
                if sorted(r[5] for r in block) != [0, 0, 1, 1, 2, 2, 3, 3]:
                    raise ValueError((study, task, key, index))
                if index == 2 and len({r[6:] for r in block}) != 8:
                    raise ValueError("Duplicate stimulus")
            for group in range(8):
                if len({r[4] for r in cells if r[2] == group}) != 8:
                    raise ValueError("Repeated frame")
    with path.open("x", encoding="utf-8", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["study", "task", "list", "position", "frame", "condition",
                         "context", "record", "probe"])
        writer.writerows(rows)
    print(len(rows), "scheduled trials")


if __name__ == "__main__":
    main(Path(sys.argv[1]))

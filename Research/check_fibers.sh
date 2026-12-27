#!/usr/bin/env bash
# From the repository root with the pinned Lean toolchain on PATH.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/Research"
export LEAN_PATH="$work"
lean -DautoImplicit=false -DwarningAsError=true -o "$work/Research/Fibers.olean" Research/Fibers.lean
mapfile -t roots < <(awk '/^theorem / {print "Elliott2023.Reach.Fibers." $2}' Research/Fibers.lean)
{
  echo 'import Research.Fibers'
  printf '#print axioms %s\n' "${roots[@]}"
} > "$work/Audit.lean"
lean "$work/Audit.lean" > "$work/audit"
leanexport Research.Fibers -- "${roots[@]}" > "$work/proofs.ndjson"
python3 - "$work" "${roots[@]}" <<'PY'
import json
from pathlib import Path
import re
import sys

work = Path(sys.argv[1])
expected = set(sys.argv[2:])
permitted = {'propext', 'Classical.choice', 'Quot.sound'}
actual = set()
for line in (work / 'audit').read_text().splitlines():
    match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    if not match or (match[2] and set(match[2].split(', ')) - permitted):
        raise SystemExit(line)
    actual.add(match[1])
names, theorems, axioms = {0: ''}, set(), set()
with (work / 'proofs.ndjson').open() as stream:
    for line in stream:
        d = json.loads(line)
        if 'in' in d:
            n = d.get('str', d.get('num'))
            names[d['in']] = (names[n['pre']] + '.' + str(n.get('str', n.get('num')))).lstrip('.')
        for k, collection in [('thm', theorems), ('axiom', axioms)]:
            if k in d:
                collection.add(names[d[k]['name']])
if len(expected) != 21 or actual != expected or expected - theorems or axioms - permitted:
    raise SystemExit((len(expected), expected ^ actual, expected - theorems, axioms - permitted))
print(len(expected), 'audited and exported roots. Axioms:', sorted(axioms))
(work / 'config.json').write_text(json.dumps(dict(
    export_file_path=str(work / 'proofs.ndjson'), permitted_axioms=sorted(permitted),
    unpermitted_axiom_hard_error=True, num_threads=2, nat_extension=True,
    string_extension=True, print_success_message=True)))
PY
leanchecker --from-export "$work/proofs.ndjson"
nanoda_bin "$work/config.json"
python3 -B Research/fiber_replay.py
python3 -B Research/experiments.py "$work/items.csv"

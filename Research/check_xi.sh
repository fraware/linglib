#!/usr/bin/env bash
# Run from repository root with the pinned Lean distribution on PATH.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/Research"
export LEAN_PATH="$work:$PWD"
for mod in Quotient Fold Profile Fixed Generation Assertable; do
  lean -DautoImplicit=false -Dbackward.isDefEq.respectTransparency=false \
    -DwarningAsError=true -o "$work/Research/$mod.olean" "Research/$mod.lean"
done
audit_group() {
  local expected=$1 mode=$2 mod ns
  shift 2
  local -a roots=() modules=()
  : > "$work/Audit.lean"
  if [[ $mode == native ]]; then echo module >> "$work/Audit.lean"; fi
  for mod in "$@"; do
    ns=$mod
    if [[ $mod == Anaphora || $mod == Dual ]]; then ns=Joint; fi
    modules+=("Research.$mod")
    echo "import Research.$mod" >> "$work/Audit.lean"
    while read -r name; do
      roots+=("Elliott2023.Reach.$ns.$name")
    done < <(awk '/^theorem / {print $2}' "Research/$mod.lean")
  done
  printf '#print axioms %s\n' "${roots[@]}" >> "$work/Audit.lean"
  lean "$work/Audit.lean" > "$work/audit"
  leanexport "${modules[@]}" -- "${roots[@]}" > "$work/proofs.ndjson"
python3 - "$work" "$expected" "${roots[@]}" <<'PY'
import json
from pathlib import Path
import re
import sys

work = Path(sys.argv[1])
expected = set(sys.argv[3:])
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
if len(expected) != int(sys.argv[2]) or actual != expected or expected - theorems or axioms - permitted:
    raise SystemExit((len(expected), expected ^ actual, expected - theorems, axioms - permitted))
print(len(expected), 'audited and exported roots. Axioms:', sorted(axioms))
(work / 'config.json').write_text(json.dumps(dict(
    export_file_path=str(work / 'proofs.ndjson'), permitted_axioms=sorted(permitted),
    unpermitted_axiom_hard_error=True, num_threads=2, nat_extension=True,
    string_extension=True, print_success_message=True)))
PY
leanchecker --from-export "$work/proofs.ndjson"
if command -v nanoda_bin >/dev/null; then nanoda_bin "$work/config.json"; fi
}
audit_group 32 std Fold Profile Fixed Generation Assertable
python3 -B Research/mutual_xi.py
python3 -B Research/exhaust_xi.py
if [[ ${1:-} == --xii ]]; then
  for mod in Origin FibresXII Coding; do
    lean -DautoImplicit=false -Dbackward.isDefEq.respectTransparency=false \
      -DwarningAsError=true -o "$work/Research/$mod.olean" "Research/$mod.lean"
  done
  audit_group 16 std Origin FibresXII Coding
  python3 -B Research/fresh_xii.py
fi

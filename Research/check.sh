#!/usr/bin/env bash
# Run from the repository root after installing the pinned Lean and mathlib cache.
set -euo pipefail
lake build Studies.Elliott2023 Linglib.Semantics.Dynamic.Plural Linglib.Semantics.Dynamic.Update.Consequence
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/Research"
for module in ElliottReach Boundary Scope Modal Instance Consequence Repair Cells Limits PhaseV; do
  lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DautoImplicit=false \
    -Dbackward.isDefEq.respectTransparency=false -DwarningAsError=true \
    -o "$1/Research/$2.olean" "Research/$2.lean"' _ "$work" "$module"
done
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean Research/Audit.lean' _ "$work" | tee "$work/audit"
python3 - "$work/audit" <<'PY'
from pathlib import Path
import re
import sys

expected = {line.split()[-1] for line in Path('Research/Audit.lean').read_text().splitlines()
            if line.startswith('#print axioms ')}
actual = set(re.findall(r"'([^']+)' does not depend on any axioms",
                        Path(sys.argv[1]).read_text()))
for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",
                               Path(sys.argv[1]).read_text()):
    extra = set(values.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f'Unexpected axioms for {name}: {extra}')
    actual.add(name)
if expected != actual or len(actual) != 73:
    raise SystemExit(f'Audit mismatch: {expected ^ actual}, {len(actual)} checked')
PY
python3 Research/replay.py
python3 -B Research/modal.py
python3 Research/bilateral.py
python3 -B Research/predictions.py

# Check the transitive proof closure from a fresh environment. The reference
# kernel and Nanoda read the same Lean export, so the exporter is shared.
mapfile -t roots < <(awk '/^#print axioms / {print $3}' Research/Audit.lean)
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; leanexport Research.PhaseV -- "$@"' \
  _ "$work" "${roots[@]}" > "$work/proofs.ndjson"
leanchecker --from-export "$work/proofs.ndjson"
python3 - "$work" <<'CONFIG'
import json
from pathlib import Path
import sys
work = Path(sys.argv[1])
(work / 'nanoda.json').write_text(json.dumps({
    'export_file_path': str(work / 'proofs.ndjson'),
    'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'unpermitted_axiom_hard_error': True, 'num_threads': 4,
    'nat_extension': True, 'string_extension': True, 'print_success_message': True,
}))
CONFIG
nanoda_bin "$work/nanoda.json"

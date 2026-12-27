#!/usr/bin/env bash
# Run from the repository root after installing the pinned Lean and mathlib cache.
set -euo pipefail
lake build Studies.Elliott2023
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/Research"
lake env lean -DautoImplicit=false -Dbackward.isDefEq.respectTransparency=false \
  -DwarningAsError=true -o "$work/Research/ElliottReach.olean" Research/ElliottReach.lean
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean Research/Audit.lean' _ "$work" | tee "$work/audit"
python3 - "$work/audit" <<'PY'
from pathlib import Path
import re
import sys

expected = {line.split()[-1] for line in Path('Research/Audit.lean').read_text().splitlines()
            if line.startswith('#print axioms ')}
actual = set()
for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",
                               Path(sys.argv[1]).read_text()):
    extra = set(values.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f'Unexpected axioms for {name}: {extra}')
    actual.add(name)
if expected != actual or len(actual) != 28:
    raise SystemExit(f'Audit mismatch: {expected ^ actual}, {len(actual)} checked')
PY
python3 Research/replay.py

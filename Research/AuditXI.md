# Phase XI verification ledger

Run `bash Research/check_xi.sh` from the repository root with Lean 4.37.1
and its companion tools on PATH and Python 3.10 or later. These modules
import Std and the previously checked Quotient file. The script builds
into a new temporary directory and replays the exported proof slice.
It does not rerun every Linglib study. Nanoda is optional in the script
and was present for the recorded replay.

## What was proved

| Module | Roots | Formal scope |
|---|---:|---|
| [Fold](Fold.lean) | 12 | Recursive signature selection, parent preservation, arbitrary path lifting, induced-frame modal invariance in both orientations, injection into bounded-length keys |
| [Profile](Profile.lean) | 3 | Minimal code-preserving restrictions, exact finite-code criterion, budget obstruction equivalence |
| [Fixed](Fixed.lean) | 8 | Relational SAT comparison, padding by an unavailable value, clause clock, both directions for every original defect observation |
| [Generation](Generation.lean) | 6 | Indexed column semantics, disjunctive reset coverage, final filter, exact common-seed target, incompatibility of split histories |
| [Assertable](Assertable.lean) | 3 | Reduced state-test wrapper, forced cycle, strict opposite signs iff all required rows are present |

The clean run audited all 32 named roots and exported 1,838 declarations.
Lean's kernel accepted the export. Nanoda recorded zero type errors and
one diagnostic printing axioms. The independent axiom list check found
only Classical.choice, Quot.sound and propext. No new proof holes or
axioms were added.

## What was executed

[mutual_xi.py](mutual_xi.py) runs the signed interpreter on 16,640
subteams, including empty selections, two tag encodings and n=3,6 with
one additional world. At every selection the positive sets are compared
to predictions. At the full input this also checks both negative sets
and both failure sets. A separate library diagnostic runs all 16 date
tables with a deletion control.

[exhaust_xi.py](exhaust_xi.py) compares generated and intended teams in
1,533 histories. This is every nonempty subset of nine two-coordinate
partial Boolean rows in three interpretations. It checks parent and
child lifting in 4,282 binary-labelled forests of up to five nodes.
An early independent implementation failed on parent tuple (0,1,1,0).
Selecting the representative child under the retained parent fixed that
error. The Lean construction already enforced this condition. The SAT
check compares 231,360 token and clock selections across all 63 nonempty
families of nonempty monotone clauses on two variables with the direct
condition and compares existence to Boolean valuation search.

## Boundaries for review

* The abstract state-test proof and the native ring result are linked
  by a written argument and finite runs. Assertability applies at the
  root of the formula. Lexical acceptability and independent empirical
  judgments are open.
* The forest proof uses labelled forest input and modal queries. A
  verified translator from all binder-free signed expressions, and a
  kernel proof of the improved numerical count, remain separate tasks.
* The SAT proof starts at the relational normal form. It does not
  formalize polynomial-time machines, the finite native row coding or
  the complete formula-to-normal-form equivalence.
* The generation theorem allows an extra constant column, an inhabited
  seed domain large enough to index the target, and freely chosen tables.
  The exact zero-write criterion uses branch-local decisions. The
  implementation-level lower and upper bounds coincide for comparable
  targets with the extra column.
* Source review and a second kernel do not constitute independent
  human semantic review. No upstream submission accompanies this work.

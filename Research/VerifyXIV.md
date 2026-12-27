# Phase XIV verification ledger

[Manuscript](PhaseXIV.md) · [Reviewer protocol](ReviewXIV.md)

## Reproduction

The parent research commit is a0d9ef474ad7e55f5fc0d41c203b6da9c88fa3f3.
Use the fork's pinned Lean 4.37.1, its Lake dependencies, Python 3.10+
and companion executables leanexport, leanchecker and nanoda_bin.
Run from the root of the Phase XIV checkout.

    bash Research/check_xiv.sh

The script builds Bilateral through Lake when LEAN_PATH is unset. With a
prebuilt native closure, supply its search path in LEAN_PATH. The recorded
run used the latter route, the pinned sources and Mathlib cache, and a
new temporary directory for the research modules. Do not count an absent
Nanoda installation as a successful second check. The script runs it when
available. No full repository build or hosted CI result is asserted.

## Formal ledger

| Module | Roots | Main statement and limit |
|---|---:|---|
| [Concrete](Concrete.lean) | 17 | Partial assignments, reset outcomes, incidence, layout, exact nonempty reversal, separation, injective enumeration |
| [History](History.lean) | 10 | Six fresh native positive updates from empty assignments with target-prefix tests |
| [Gaps](Gaps.lean) | 5 | Five-slot bound on well-founded orders, repetitions allowed |
| [StrictXIV](StrictXIV.lean) | 4 | Strict unary persistence, equivalence of missing argument and undefined sign, transfer of five-slot bound |
| [SingleXIV](SingleXIV.lean) | 3 | Exact cyclic closure for one referent at the indexed incidence level |
| [Compress](Compress.lean) | 22 | Binary reset image, induced representative frame and modal invariance |
| [CountXIV](CountXIV.lean) | 7 | Numerical bound via enumeration and an injection into Fin K |
| [Sharp](Sharp.lean) | 13 | Distinguishable canonical points and necessity for any frame preserving their local theories |
| [TraceXIV](TraceXIV.lean) | 2 | Arbitrary old tuples with at most two codes per retained class under the stated preservation and restoration hypotheses |
| [FiniteFilter](FiniteFilter.lean) | 5 | Finite-domain version of Miss.filter with zero present |
| [FiniteSAT](FiniteSAT.lean) | 24 | Exactly assembled two-reading expression over finite entities and arbitrary selected subsets |
| [TablesXIV](TablesXIV.lean) | 9 | Dummy flag localization, index window and dense table entry bound |

The clean run audited 121 theorem roots. The Lean kernel accepted the
export. Nanoda checked 6,269 declarations with zero type errors and one
pretty-printer diagnostic for axioms. The independently parsed axiom
list contained only Classical.choice, Quot.sound and propext. No new
axioms or admitted proofs were used. The initial 92-root run is included
in the larger one. Their declaration counts should not be added.

## Executable evidence

[audit_xiv.py](audit_xiv.py) checked the following.

* All subsets of the sharp three- and five-point examples.
* All 4,096 main-world subsets of the size-six one-referent construction
  using direct order comparisons. This is separate from signed interpretation.
* 57 signed sentence evaluations at six stations. Each of three modes
  evaluates the full team and all 13 one-row deletions, then five settings
  of two binary registers. All output sets were checked on the full cases.
  On deletions the check concerns the positive output.
* 262,144 combinations of a relation on four symbols and a subset of
  two permitted symbols. The filter before clipping equals the filter
  after dropping the out-of-range symbol and adding dummy edges.

[profiles_xiv.py](profiles_xiv.py) independently enumerated 141,267 labelled
configurations on three specified incidence shapes with two minimal rows,
four upper rows and three tests. Of these, 44,850 succeeded on the full
input. The largest minimum was five. The enumeration is exhaustive within
those shapes and the declared profile restrictions only. Ordered duplicate
types count separately. These counts carry no statistical interpretation.

## What remains external

The proof of the modal lower bound uses canonical frames. Their realization
by binary-reset assignments with freely chosen labels is written. The
five-row lower example and single-gap argument are mathematical arguments
with finite checks. The one-referent family has a checked combinatorial
theorem and an executable interpreter, separate from the native three-role
history. The tuple lower example uses the written two-bit encoding.
The finite SAT result proves semantic equivalence, not a fully mechanized
complexity class result. The linguistic examples are proposals for human
review. No participant study, external review, publication or upstream
submission accompanies this supplement.

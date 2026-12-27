# When does projection survive a discourse?

Research supplement for the fork only. The proposed study change remains isolated in
`f1aa2e0fb27bd1935685dcd3caf7d9be5486d3e5`. This directory is outside Lake's default targets.

## Reproduction

From the repository root with the pinned Lean 4.37.1 toolchain, Python 3.10+ and mathlib
dependencies available, run `bash Research/check.sh`. On a fresh checkout, fetch the cache
with `lake exe cache get` first. The script builds the study, compiles the supplement
with warnings treated as errors, checks the axiom lists of 28 exported theorems, and
runs an independent finite implementation. The executable proof is in
[ElliottReach.lean](ElliottReach.lean). [Audit.lean](Audit.lean) lists the claims.

## Result and scope

Take a state in which all assignments have the same domain. At each existential, let its
variable be absent on the entire input passed to that existential. This is a sufficient
condition imposed here. It is checked separately on each truth-table row.

* `Fresh.safe` proves that every output extends an input and that compatible outputs
  have the same point and truth value. Two points are compatible if they share an upper
  bound in the assignment-extension order. The proof covers arbitrary trivalent tests,
  negation, every lifted binary truth function and fresh existential binding. Conjunction,
  disjunction and the dual universal are instances. The inductive predicate certifies
  a derivation using the actual library operations.
* `Reached.projection` covers every finite sequence of these operations, choosing any of
  the three outputs at each step. The final probe uses a fresh variable distinct from the
  free one and assumes a nonempty individual type. The proof preserves the stronger
  separation property through every step, then applies the study's gap theorem.
* `all_lifts_iff` characterizes the largest class of operand pairs safe for **all** binary
  truth tables on a given antichain input. Test only the constant-true table, which merges
  every cell. Each other bivalent output is a subset of that union. The unknown output is
  a subset of the input. For a particular table, `gap_lift_iff` gives the exact pair of
  cells needed to witness failure. `gap_assign_iff` detects the obstruction to rebinding
  by ignoring the overwritten coordinate. These are semantic criteria. A largest syntactic
  fragment for a fixed choice of connectives remains open.

## A minimal failure from a uniform input

One world, two individuals denoted 0 and 1, three variable indices. Write an assignment
as (x,y) and a dash for undefined. The final probe uses a third, fresh index z.

| Positive update | Result |
| --- | --- |
| Start with the empty assignment and assert ∃x True | (0,–), (1,–) |
| Assert (x = 0) ∨ ∃y (x = 1 ∧ y = x) | (0,–), (1,1) |
| Assert ∃x True again | (0,–), (1,–), (0,1), (1,1) |

The relation in parentheses inside ∃y is one binary atomic test. All three steps satisfy
Linglib's `Assertable`. The middle state is separated. Overwriting x erases the original
disagreement, leaving (0,–) below (0,1). For empty R the negative update of ∃z R(z,y)
retains (0,–), which (23b) excludes. The probe tests the resulting state and is not one
of the construction steps. Using z instead of x for the last assertion is a finite
negative control.

`Cost.lower` and `Rebinding.sharp` prove minimality in **number of existential constructors
from an arbitrary uniform starting state**. The first row supplies that starting state.
Two binders suffice after it, counting positive sequencing as conjunction. This is not
a bound on words, domain size, binders from the empty assignment, or the cost of the probe.
The logical example does not establish that natural discourse licenses this rebinding.

## Source correspondence and adversarial checks

See [Elliott, SALT 33, pp. 673–676](https://journals.linguisticsociety.org/proceedings/index.php/SALT/article/download/33.033/5258/11761)
and the [existing record](../checks/elliott-2023.toml). The paper motivates the operators.
The characterizations and bounds here are deductions about their encoding.

1. Linglib follows the prose around (21), keeping earlier values fixed. For the displayed
   domain-only relation, `Domains.denial` changes the two subsistence tests of (23a) only.
   `Domains.projection_iff` proves that all interpretations agree with (23b) exactly when
   same-world domain inclusion preserves the free variable's partial value.
   `Domains.fails_on_uniform` separates the readings already in the first row above.
   This comparison does not redefine the entire calculus under the second reading.
2. The printed (26a) and the surrounding text differ. The assertion proofs follow the
   library and the prose on p. 675, requiring the unknown update to be empty.
3. [replay.py](replay.py) computes the signs and subsistence directly, independently of
   the Lean proof. It checks all 512 subsets of the nine partial assignments of x and y
   with z fresh, 1,024 ordered reassignment tests and 16,384 state–relation–reading
   combinations. Universal projection holds on 104 states for extension and 28 for domain
   inclusion. Finite enumeration does not certify the universal results.

No human sign-off is asserted. Neither the finite replay nor Lean adjudicates authorial
intent. An upstream review should focus on the study's existing vocabulary and the exact
projection statement before considering any larger supplement.

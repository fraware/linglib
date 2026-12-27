# When does projection survive a discourse?

Fork-only supplement. The [single-file review candidate](https://github.com/fraware/linglib/compare/b79990d4b4cdd6de671941cdd9b0646d841fc457...12663d680f1a5361bbf1520049aabfdb35d8965b)
has an independent proof and imports none of this directory. This branch builds on the
more general projection lemmas in `f1aa2e0`. See [the review notes](Submission.md).

## Coherence and nested contexts

[Phase VII](PhaseVII.md) proves a representation theorem for coherent
modal decisions, constructs a compositional model of anaphoric free choice,
transfers plural completeness to native registers and establishes a sharp
2L + 1 separation bound for L disjoint leaf tests.
Run `bash Research/check_vii.sh` for the separate proof and interpreter checks.

## Epistemic tests and plural updates

[Phase VI](PhaseVI.md) studies when mixed witnesses produce identical positive
and negative outputs after epistemic possibility, derives dependency completeness
for a fresh product-state construction and proves an exact preservation criterion
for one anaphoric free-choice family. Run `bash Research/check_fibers.sh` separately.
The [review worksheet](Review.md) and [pilot protocol](Pilot.md) are prospective.

## New comparison

[Which witnesses survive a negative existential?](Scope.md) compares a closed
formula on three readings of denial and tests the inference in Elliott and Sudo
(2025), §5.2. The two-world instance preserves the premise and empties the
sequential conclusion. It also satisfies the weaker requirement of two
separately available possibilities. The note records the scope, countermodel,
controls and unresolved linguistic questions.

## Consequence and a candidate repair

[Consequence](Consequence.lean) checks three notions from Veltman (1996, §1.2)
on the world projection, plus nonemptiness, inclusion and survival. Each fails
for the sequential conclusion. Separate initial possibilities follow.
This matters because [Goldstein (2019), §9.2](https://doi.org/10.3765/sp.12.23)
explicitly allows different worlds in a related disjunctive restrictor.

[Repair](Repair.lean) keeps positive existential introduction pooled and
evaluates its denial on each input point. For (120) the premise now retains
exactly worlds with a nonreader, a reported reading and no unreported reading.
This yields world inclusion for (117) with this scope. The assignment-level
conclusion still introduces referents. [Cells](Cells.lean) proves conditional
agreement for a complete plural dependency matrix. Coverage of students and
exact read pairs are hypotheses, not derived updates.

[Limits](Limits.lean) separates ordinary from exclusive contributions and
studies a limitation of the repair. Pooled might under an existential can
succeed while local denial keeps a point with positive descendants. Removing
all such denials yields the greatest conflict-free subset for a fixed relation.
This set lemma does not prove global coherence of nested updates.
[predictions.py](predictions.py) tests both variants on the reading/reporting
fragment using [bilateral.py](bilateral.py). Of 65,536 two-world tables, 18,880
give a nonempty repaired premise and 1,600 retain both worlds. The guard changes
none of the target outputs on these inputs. It does not restore all embedded
denial predictions. See [Elliott and Sudo (2025), §5.2 and fn. 31](https://doi.org/10.3765/sp.18.2)
for the authors’ qualifications on first-order quantification.

## Reproduction

From the repository root, run `lake exe cache get` and then `bash Research/check.sh`.
Use Lean 4.37.1, the pinned dependencies, Bash 4+, Python 3.10+ and the toolchain's
`leanexport`, `leanchecker` and `nanoda_bin`. The supplement sits outside the default build.

The script compiles the modules imported by [PhaseV](PhaseV.lean) with
warnings as errors, checks the axiom lists of [73 results](Audit.lean),
runs finite replays, then sends their transitive proof closure to Lean’s
kernel and Nanoda. Both use the same export.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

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
  by ignoring the overwritten coordinate. For strong Kleene conjunction and disjunction,
  `Form.pass_iff` supplies an exact recursive test on antichain inputs. At a binder check
  the random assignment. After checking both operands on their actual row inputs, compare
  distinct cells merging into false for conjunction or true for disjunction. This permits
  safe reuse. It characterizes safety at every intermediate state and all three signs.
  Final-output safety alone is weaker. The test depends on the state.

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
of the construction steps. In fact, `Rebinding.after_reset` proves that every unary
test P(y) is assertable despite y being unfamiliar. Changing just the final binder and
its bound occurrence to fresh z makes every such test unassertable (`fresh_control`).
Assertability rules out undefinedness. It does not imply truth or informativeness.

## What is minimal?

`Cost.lower` and `Rebinding.sharp` give a sharp lower bound of two existential
constructors from a uniform input, attained after the first row. From assignments
with empty domains the sharp bound is three (`Cost.empty_lower`, `Rebinding.sharp_empty`).
Every witnessing derivation writes at least two distinct names and repeats a name
(`Writes.two_names`). Even unrestricted overwrites preserve isolation of an empty
assignment at its world (`Cost.isolated`). The simpler empty/richer pair at one world
is thus unavailable from that start.

The cost counts occurrences in derivations built from arbitrary trivalent tests, negation,
lifted binary truth functions and existential binding. Positive sequencing uses conjunction.
The probe is excluded. No claim concerns minimal words or empirical felicity.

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
3. [Elliott and Sudo (2025), p. 16, fn. 12](https://semprag.org/index.php/sp/article/download/sp.18.2/sp.18.2/13607#page=16)
   explicitly allow destructive assignment and discuss guarded assignment. Linglib's Heim
   file-change novelty condition blocks the reset (`blocks_reset`). This observation
   concerns one operation. [Charlow](https://simoncharlow.com/papers/DESTRUCT.pdf)
   discusses alternative indexings. The formal contrast above concerns fixed indexings.
4. `Worlds.denial` applies (45) of Elliott and Sudo to the same binary atomic scope.
   On freshly reached states, with nonempty individuals and a novel probe distinct from y,
   the two denials agree for all R exactly when y has a single partial value per world
   (`Worlds.agree_iff`). In one world with y taking both Boolean values, let R(d,a) hold
   iff d = a and a = true. Assignment descent retains the world via false. World filtering
   removes it via the positive witness for true (`Worlds.distinguish`). This comparison
   needs no rebinding and isolates a single operator from each account.
5. [replay.py](replay.py) independently enumerates 512 subsets of the nine partial
   assignments to x and y in one world with two individuals and z fresh. It checks 1,024
   reassignments, 24,576 state–relation–reading combinations and all four unary tests.
   Agreement with (23b) for every binary relation holds on 104 states for assignment
   extension, 28 for domain inclusion and 22 for world filtering. These counts describe
   a finite space, with no weighting for discourse reachability.

No human sign-off is asserted. Authorial intent, natural-language licensing and priority
in the literature remain separate questions.

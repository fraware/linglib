# When provenance changes the size of a semantic witness

Mateo Petel · Research draft · 27 December 2026

Consider a timetable reconstructed from incomplete records. One slip
identifies a room, another a time, and a complete booking identifies both
and names the instructor. Two bookings might complete the same room slip
even when they are incompatible with the same time slip. Which facts
are retained on the slips determines which bookings count as alternatives.

This note isolates an effect of that choice in a proposed modification
of bilateral update semantics. With m strict predicates on one argument,
either three rows always suffice to witness a discrepancy, or the smallest
witness inside a given input grows arbitrarily large. If we erase every
field except the argument, some witness of size at most m + 2 survives.
The second claim changes how to interpret the first. The large examples
depend on the representation of alternatives.

## The comparison

Fix a finite set K of m tests, worlds W, individuals E and interpretations
P(k,e,w). Rows are worlds paired with partial assignments. Write a ≤ x when
the worlds agree and x preserves every assignment in a. In the strict
reading a test has no sign at a row missing its argument. Otherwise its
sign is the ordinary truth value. All tests use the same argument.

A team succeeds if some test has a negative output and every negative
output disappears when we apply the following rule to each test. Suppress
a denial at x if some selected a ≤ x has a selected extension y affirming
that test. This is the atomic case of the experimental Joint.prune
operator. [ReferenceXV](ReferenceXV.lean) connects the coverage description
to Linglib's pred1 and reevaluation on subsets.

For a successful finite T, minimize |S| over successful S ⊆ T. Recompute
all updates on S. The interpretation stays fixed. We ask for a uniform
bound on these minima across inputs. The smallest example built from
scratch is a different optimization problem.

## The lexical criterion

In one world collect the realized profiles p ⊆ K, one set of true tests
per individual. Discard K itself. Repeatedly delete p if some k outside p
has no remaining provider q with

    k ∈ q     and     p ∪ q ≠ K.

The second condition means that p and q share a negative judgment.
Stop at stability. With r explicit profiles, scanning pairs and their m
bits over at most r deletion rounds costs O(m r³) elementary bit checks
using unions accumulated per profile, for positive m and r. This bound
presupposes the realized profiles have been supplied.

**Theorem.** If the survivors are empty in every world, every successful
team has a successful restriction of at most three rows, with any number
of other registers. If some world has survivors and E is infinite,
minimum sizes are unbounded already with m auxiliary registers and
one argument. Only the finite teams vary. [ProfileDichotomy.classification](ProfileDichotomy.lean)
checks the equivalence in Lean. [ProfileCore](ProfileCore.lean) checks
the upper implication and a rank certificate for elimination. A viable
family survives every round by induction. A nonempty fixed point itself
is viable. This last algorithmic equivalence is a written argument.

For three predicates the surviving obstruction exists precisely when
100, 010 and 001 occur together in one world. For four, consider 1100,
1010, 0101 and 0011. Each profile gets both missing positives from its
two noncomplementary neighbors. Removing any one profile destroys
viability. Every inclusion-minimal cover here has just two profiles.
Counting the profiles needed to cover K would miss the obstruction.

### Why the bound is three

Suppose no successful triple exists. Choose a world containing a denial
and keep the proper profiles of resolved rows in that world. Each missing
test has a provider with a shared predecessor by success. If the two
profiles covered K, their rows and that predecessor would already
succeed. Every denial in those three rows would have a positive witness
above the same predecessor. Thus providers share a negative test with
the requesting profile and themselves belong to the family. This proves
viability. The argument does not pool profiles across worlds.

### How to force long witnesses

For each surviving p take copies of its resolved row. For each j create
copies of a blank record carrying only field j. A p-row has a value for
field j exactly when j is absent from p. Connect the copies by matching
the j-field values. Give each incidence the color (p,j). A blank j-record
then has one extension of every surviving profile lacking j. Every
denial has a provider above such a blank by viability.

In any successful restriction start at a resolved denial k. Its common
predecessor with a provider cannot already identify the individual.
It must be a blank record carrying a field j. The provider affirms k
and denies j. Follow that new denial. The two successive incidences
at a blank have different colors because the profiles differ. At a
resolved record, leaving through j again would never supply j. Thus
consecutive colors always differ.

The finite matchings ensure this walk visits enough different copies.
For target length L, take all tables assigning one involution of
{0,…,L} to each color. A sheet assigns a permutation to every table.
Crossing an incidence composes each permutation on the left with that
table's involution for its color. The operation reverses itself. For any
walk, consider the table that swaps i and i+1 for the color of step i,
for each i < L. Swaps of the same color are disjoint. Pick a coordinate
sent to 0 by the starting permutation at this table. It reads i after
i steps. Taking L = 2b forces b+1 distinct resolved rows. The sheet set
is finite and extremely large. This is an existence construction.

[FiniteWalk](FiniteWalk.lean) proves the clock argument.
[SupportWalk](SupportWalk.lean) proves the color condition.
[ProfileTeam](ProfileTeam.lean) builds actual partial assignments and
checks the native comparison. An infinite E supplies distinct codes
for the finite sheet set at every bound. With fixed finite E and a fixed
finite register set, the number of assignments per world is bounded.
A successful restriction can be taken in one world, even if W is infinite.

### What erasing the other fields does

Take a denial at x and a supporting predecessor a. That predecessor
must lack the shared argument. Erasing all other registers makes a
a predecessor of every projected row in its world. For each test take
x itself if it affirms the test, otherwise take one provider from the
original successful team. Their projections, a and x suffice.
[ForgetProvenance.compress](ForgetProvenance.lean) formalizes this
one-way implication. The projected rows need not belong to the original
team. The result asserts neither preservation of every judgment nor
a sharp numerical bound.

## How far does the criterion extend?

The following extension is a written proof. Suppose a blank has no
positive outputs. Its denials are any fixed function D(U) ⊆ K of the
union U of the positive profiles extending that blank in the selected
team. Resolved rows remain strict. Recompute U after every deletion.
This includes the strict, absence and local support rules in
[PoliciesXV](PoliciesXV.lean). It excludes rules depending on the number
of extensions, sentence history, or global admissibility.

Call a proper union U admissible if D(U) ⊆ U. For a nonempty family F of
proper realized profiles in one world, keep an admissible U if it is
the union of the profiles in F contained in U. Require that for every
p in F and every k outside p, some kept U contains p and k.

**Claim.** With access to sufficiently many distinct tag values, such
a family exists exactly when witnesses are unbounded over teams with
arbitrary auxiliary fields. One field per proper union suffices.
Otherwise m + 2 rows suffice for m ≥ 1.

*Necessity.* Start with a resolved denial if one exists. In its world
use all proper resolved profiles. For each denial descend from a
supporting predecessor to a minimal row a. It is blank. Its denials
must be covered from a itself, hence D(U) ⊆ U. If U = K, keep a, the
resolved denial and one provider per test. Every selected denial is
covered. Otherwise every resolved extension has a proper profile, and
U is exactly the union of the family members contained in it. This
supplies the required U for each demand. If there are only blank
denials, every resolved row affirms all tests. Keep a denying blank,
a supporting ancestor and one resolved provider. When the denying
blank has a resolved extension, choose that extension and use the blank
itself as ancestor. Otherwise its union stays empty. This preserves
the chosen denial and covers all selected denials. With zero tests
success is impossible.

*Sufficiency.* Repeat the finite matching construction with labels U
in place of j. Join each p to every kept U containing it, omitting unused
empty groups. Each blank now sees exactly U, hence all its denials
are covered. Every successful restriction contains a resolved record,
since success needs a positive provider. That record has a proper
profile. Follow a denial to a provider through a shared U and next
demand a test outside U. This forces a different label. The same clock
argument applies. No monotonicity of D is used.

Only the admissibility bits for proper unions enter the criterion.
For three tests [the executable check](check_profiles.py) compares
all 128 such bit patterns on all 256 profile systems with independent
subfamily enumeration. This tests the finite criterion, not the proof
for arbitrary teams.

## A small discourse experiment

A school runs two workshops in each room. In room i the workshops
occupy periods i and i+1 modulo the number of periods. Assign one
instructor per workshop in cyclic order, repeating three instructors
who each teach a different subject. Retain the bookings and two indexes
of incomplete slips, one by room and one by period. The generator uses
only room, period and instructor. For n a positive multiple of six,
there are n bookings and n incomplete slips. Every booking has two
neighbors that supply different missing subjects. Following either
obligation forces its slip and the corresponding neighbor. The connected
cycle forces all 2n rows. The six-booking check evaluates all 4,096
restrictions. This is a fixed record generator with a written induction,
not a compositional derivation from English.

The empirical question is whether a listener treats a room-only slip
as a less informative account of either booking. A separate event,
a referent known to exist with an unknown name, and a missing discourse
referent support different analyses. Present the same bookings with
room and period labels retained or redacted. Compare explicit denials,
uncertainty and rejection of the pronoun. Elicit possible matches for
each slip before testing inference. If listeners reconstruct the same
matches after redaction, the projection manipulation has failed. If
they treat a blank as introducing an unnamed individual, the strict
missing-register interpretation needs separate support. No participant
data or independent review are reported.

## Scope and related work

[Elliott and Sudo (2025)](https://doi.org/10.3765/sp.18.2) motivate
the broader problem of anaphora and free choice. The pruning comparison
here is an experimental modification. The theorem concerns atomic
outputs and does not establish a language judgment or a defect in the
published analysis. [Haak et al.](https://arxiv.org/abs/2006.06953)
study minimum and minimal satisfying teams. [Hannula and Hella](https://doi.org/10.1016/j.ic.2021.104759)
study maximal subteams and safety games. Finite covers of increasing
girth are standard, for example [Banks et al., Lemma 2.3](https://doi.org/10.1093/imrn/rnab152).
The candidate contribution is the precise lexical test for this native
comparison and its sensitivity to provenance. Priority remains open.

## Verification and separate complexity result

Run `bash Research/check_profiles.sh` with Lean 4.37.1, the pinned Lake
dependencies, leanexport, leanchecker, nanoda_bin and Python 3.10+.
The run used a prebuilt native dependency closure through LEAN_PATH
and rebuilt the research modules in a temporary directory. The 21 roots
exported 7,716 declarations. Lean accepted the export. Nanoda reported
zero type errors and one diagnostic printing axioms. The export audit
found only propext, Classical.choice and Quot.sound. No full repository
build or hosted CI claim is made.

The two finite algorithms agree on all 65,536 four-test systems, with
46,976 positive results. The three-test count is 32 of 256. Systems
are sets of profiles including the empty system as a boundary case.
Uniform counts over these systems convey no empirical frequency.

[ClauseSplit](ClauseSplit.lean) concerns a different fixed sentence.
For C ≥ 1 mixed CNF clauses over m variables, split each clause into
its positive part with a fresh selector and its negative part with
the negated selector. The native subteam equivalence and storage bound
255(m + 3C)² are checked. The empty conjunction is satisfiable and
handled separately by mapping to a fresh positive unit clause. The
script checks all 1,024 assignment and formula pairs with two variables
and two clauses. Construction and evaluation time remain written
arguments in [the earlier note](PhaseXIV.md). No machine-checked
NP-completeness claim is made.

This draft, proof code and tests were developed with AI assistance.
The kernel checks cover formal statements. Scientific interpretation
and the scope of any publication remain subject to author review.

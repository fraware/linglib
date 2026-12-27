# When does a discourse lose the identity of its alternatives?

[Proofs of incidence](Origin.lean) · [Quantifier clauses](FibresXII.lean) · [Numerical SAT encoding](Coding.lean) · [Interpreter checks](fresh_xii.py)

## 1. Location of the overwrite

[Phase XI](PhaseXI.md) used a team containing both partial assignments and
their extensions. Here the input to the sentence is separated. All seven
antecedent updates introduce fresh names. A single destructive occurrence
inside a possibility test produces the overlap. This distinguishes fresh
antecedents from a global ban on overwriting. We compare the original
pooled clauses with the fork's Joint proposal. Joint is an experimental
alternative. Neither the construction nor its linguistic interpretation
is attributed to Elliott and Sudo.

**Claim.** For n a positive multiple of three the generated team has
minimum exclusive reversal size 2n+1. Both the generating program and the
diagnostic have fixed syntax. The entity domain and predicate extensions
vary. Size is measured on subteams after the history, before the sentence.
This is not a bound on the number of initial worlds or a result about
subteams of the two-row input to the entire program.

### Generate the alternatives

Take two worlds with one empty assignment each. The common domain is
0 through 2n−1. Bind seed to all values in world 0 and to 0 alone in
world 1. Read even 2i as station i and odd 2i+1 as segment i leaving it.
Segment i has colour i mod 3 and joins i to i+1 modulo n.

Use one tag and one role register per colour. Each station records both
incident segment indices in their tag slots and the corresponding roles
0 for outgoing and 1 for incoming. Each segment records only its own tag.
World 1 records no tags or roles. Adjacent colours differ, including at
the wrap. These six columns are partial functions of world and seed.

For each column c perform Skip_c(seed) or ∃c Graph_c(seed,c). The skip
predicate is the complement of the graph's domain. On the skip cell
the child has no successes and every row is denied. On the other cell
each parent has exactly one positive child and no negative parent.
The cells are evaluated separately, which matters for pooled denial.
The two disjunctive arms both succeed globally since there is always a
skip and a fill. Thus both ordinary disjunction and the interpreter's
two-arm modal disjunction yield exactly the intended rows at every step.
Distinct rows in a world have incompatible seeds. Every antecedent step
covers all its inputs positively.

### Test the alternatives

Write B for the three-box test of Phase XI, R for ∃seed(seed=0), and
Open for a unary predicate true throughout world 0 and false throughout
world 1. Use the fixed sentence

    ∃z (◇(R ∧ B) ∧ (◇Open(z) ∧ ◇¬Open(z))).

The two possibility tests on the right use the same z. A separate
possibility on the left returns to the pre-reset rows. The reset alone
would fail to preserve their old seeds under value descent.

**Proof.** Select any nonempty subteam. Binding z makes one copy per
domain value. On the positive path through R all seeds become 0, with
no other change. The common constant is inert. Different values of z
cannot interact under value extension. In each copy a selected station
i denies its outgoing role predicate. Joint deletes this denial exactly
when a selected positive station shares a selected ancestor. Distinct
stations share one only through an incident segment. The preceding
station's incoming colour differs from i mod 3, and the next station
has precisely that incoming colour. Consequently a denial is blocked
exactly when segment i and station i+1 are selected. The original
calculation retains every such denial, also under domain-only descent.

The negative box detects the corresponding denial, and negative
conjunction of state tests takes the union of the negative switches.
Possibility now broadcasts the existence of a surviving denial. The
right conjunct succeeds precisely with both worlds present. Thus the
original pooled positive output is the full extension iff a station and
the anchor are present. Joint additionally needs an unblocked station.
Starting at any station with no unblocked station forces the entire
cycle and all segments. This proves necessity even for one-sided
positive disagreement.

On that full team the original existential suppresses every denial by
world. In each singleton-origin fibre the right conjunct is uniformly
negative. Strong Kleene sequencing makes the whole scope negative on
that fibre even when its left test is undefined. Joint's local denial
selects every parent and no pooled positive child suppresses it. Both
root unknown sets are empty. This proves sufficiency. Removing R leaves
every station protected by its distinct seed, restoring positive
agreement on every subteam. This last assertion concerns positives only.

**Formal boundary.** Origin.collision proves the endpoint and colour
calculation from a specified common-ancestor relation. Origin.copies
handles arbitrary nonempty copy domains. FibresXII.minimum uses actual
per-origin quantification, with hypotheses for the two pooled positive
conditions and the singleton scope signs just derived. Its cone check
uses parent-to-child comparison, sufficient in the zero-positive case.
Deriving these hypotheses from native operators and deriving the
common-ancestor relation from actual partial maps remain written steps.
The modules import Std-based research proofs, not Mathlib or a compiled
Linglib study.

### What if every write is fresh?

For value descent on both sides, the two-level argument in
[Phase X, §5](PhaseX.md) extends from common initial domains to
pairwise incompatible origins within each world. Every derived row
extends an original row by freshness or is a retained input. It has a
unique origin since a common extension would witness compatibility.
Hence every descent comparison, including the shared parent in pruning,
stays within an origin. Freeze nonemptiness, uncoveredness, modal arm
gates and per-world support tests in evaluation order. Atomic operations,
extensions, Boolean set operations, local fibres and pruning then act
origin by origin. Each frozen test asks for existence of a contributing
origin globally or in one world. Unroll the finitely many earlier bit
patterns as in Phase X, including final coverage and nonemptiness tests.
Retain one origin per true global test and one per true local test in
each retained world. Restriction retains all true reports and creates
none. This bounds exclusive witnesses for fixed syntax independently of n.
It assumes a single common evaluation input, no external projection or
independent union, and fixed globally fresh names. Domain-only descent
across distinct seed values breaks this proof. Under the stated
value-preserving assumptions, one destructive occurrence is sufficient
and zero is insufficient for unboundedness on separated inputs.

## 2. Numerical coding of the fixed reduction

Coding.encoded_sat proves both directions for every finite variable
type Fin m, every nonempty indexed clause list in Fixed.Input, and
every original Bad observation. Clause copies use 4i+1 and 4i+2.
Positive and negative tokens use 4v+3 and 4v+4. Zero is unselectable.
Every allowed code is at most 4(last+1+m). Coding.commute transports
the Miss.filter predicate through the injection. Coding.transfer handles
dummy edges. Coding.clean_image handles the nested conflict filter before
the negative clause test. Coding.flags_correct assembles the four tests.
The trigger recognizes any selected second-copy code.

The relational statement quantifies over naturals. To tabulate only a
finite domain restrict producers and targets to allowed rows, plus the
dummy. For allowed producers in the four padded tests, every real output
is an allowed clause copy provided the occurrence relation is restricted
to valid clause indices. Set occurrences outside the list to false.
In the clock tests the target condition in the relation must likewise
restrict k to the list when materializing the table. Deleting any
out-of-range edges leaves incoming edges on selected rows unchanged.
Non-targets retain a dummy edge and targets have no outgoing edge.
The conflict filter maps valid positive tokens to valid negative ones.
Thus O((last+1+m)²) cells suffice for each explicit table under dense
variable numbering. These finite truncation arguments are on paper.
Composition with the native study, running-time formalization and full
NP-completeness certification remain open.

## 3. Sharpness and the limits of a decision procedure

The count N_h of [Phase XI, §2](StructureXI.md) is exact for forests
of height at most h with primitive child edges, L mutually exclusive
node labels and tests for roots, children and global existence. Here
height counts vertices. Define a characteristic test for a reduced type
by asking for its label, one child of each listed type and no child
outside that list. A leaf requires no children. Distinct types at the
same remaining height are disjoint by induction. Require a root for
every possible type of height at most h. Each such root needs distinct
children for distinct types, with disjoint subtrees of at least the
inductively required sizes. Root subtrees are disjoint too. Summing
forces N_h vertices. Taking one canonical tree per type attains it.
Folding duplicate siblings and duplicate roots preserves both directions
of the parent relation, proving the upper bound. This is a worst case
over queries of unrestricted size. The language explicitly observes
forest structure. The elimination forest used to compress assignment
orders is generally hidden, leaving sharpness there open.
[count_xii.py](count_xii.py) independently enumerates nine small cases,
including 512 root types and 4,608 vertices at L=2, h=3.

There is a computability obstruction to an unrestricted effective
criterion. Suppose a class is presented by a total membership algorithm
on a finite model and a subteam, closed under deleting rows in that
model. Given a machine M, accept precisely the canonical generated models
above with n divisible by three and all their subteams, provided M has
not halted within n steps on empty input. Canonical numbered domain,
tables and subteam inclusion are decidable by reconstruction. The domain
retains n after deletions. If M halts, model sizes are bounded, hence
every formula has bounded finite witnesses. Otherwise even our single
fixed sentence has unbounded finite witnesses. A universal decision
procedure for either question would decide halting. This argument also
works under isomorphism by finite search. It concerns a class supplied
as a program, not a particular finite structure or a class defined by a
restricted structural formalism. For an explicit finite list, enumerate
subteams and take the maximum of finite minima. Finding a useful
intermediate presentation remains open.

## 4. A linguistic test for the reset assumption

Start with the library example in [Phase XI](PhaseXI.md). In one report
the branch opens on both dates. Three catalogue records refer respectively
to the checked-out copy, the available copy and an unresolved copy.
The rival report closes the branch on both dates and leaves the copy
unresolved. Assign a distinct record number to each record in the first
report. Keep all four records in both conditions.

* Retain condition. “For the next check, keep each record under its
  original number.”
* Replace condition. “For the next check, replace every record number
  with the same batch number. Keep the copy information as recorded.”
* Target. “There’s a day when the branch might be open and might be
  closed, and it’s possible the copy isn’t on loan.”

The intended reading takes the availability possibility inside the
day quantifier, with the numbering instruction affecting only the
availability check. Elicit a paraphrase and test that scope explicitly.
Under that reading substitute ◇¬Loan(x) for B in the formula above.
The retain condition has a negative Loan row protected by its own
identifier. Replacement lets the unresolved record block it under
Joint. With the unresolved record removed, replacement should have
no such effect. A second control keeps identifiers and adds a shared
batch field. This should behave like retention. A successful manipulation
check asks whether the original record number is still recoverable.

Collect separate responses for support, rejection and failed reference.
Counterbalance names, order and which copy is available. The primary
contrast is the change in explicit rejection after replacement with
versus without the unresolved record. Treat failed reference as a
distinct response. Test retention against adding a field before
attributing any difference to loss of identity. The wording directly
manipulates information management. Ordinary conversation might preserve
identity despite relabelling or reinterpret the target distributively.
No participant responses or independent expert review were obtained.

## 5. Replay and limitations

Run from the fork root using Lean 4.37.1 and Python 3.10+.

    bash Research/check_xi.sh --xii
    python3 -B Research/count_xii.py
    python3 -B Research/library_xii.py

The first command retains the XI checks and audits 16 further theorem
roots. Lean accepted both exports. Nanoda checked 1,801 declarations
for XII with zero type errors and one axiom-printing diagnostic. The
axiom audit allowed only Classical.choice, Quot.sound and propext.
The two exports share dependencies. Their counts are not additive.

The new interpreter run checks every subset at n=3 and the full team
and every one-row deletion at n=6. Each runs both treatments under
original value descent, original domain descent and Joint. It compares
positive sets throughout and both remaining signs for the full reset
case. The generator is checked with ordinary and modal disjunction.
The library script checks all three output cells in 18 combinations of
record presence, numbering and interpretation under the stipulated scope.
The linguistic test remains a design proposal, separate from the
ring regressions. None of these checks reruns the full upstream build.

# Structural criteria, compression and reachability

Companion to [the signed comparison](PhaseXI.md). This note distinguishes
a complete invariant for an observation language from simpler sufficient
conditions on unlabelled assignment orders.

## 1   Finite profiles beyond single-successor graphs

Fix a finite set of signed atomic labels. For a finite team, label each
row by its atomic bits. At round d+1 give each row its previous type,
the set of previous types above it and the set below it, using reflexive
descent. For differing orders include both pairs of directions. The
spectrum at d is the set of row types at that round, including the empty
spectrum for an empty team. Recompute the spectrum after every deletion.
This last operation matters since the types depend on the whole input.

For each fixed d and fixed palette, finitely many spectra exist. Boolean
queries with d nested edge moves, and global existence, are determined
by the spectrum. For local evaluation one also needs the local type.
This follows by induction. Conversely a type has a characteristic query.
Specify the atomic label, then require a witness of each listed neighbor
type and forbid any unlisted type, in each direction. Global existence
and negation express exact spectra. Allow Boolean constants at team
level to handle the empty spectrum.

**Criterion.** On a deletion-closed class the following are equivalent.

1. Every Boolean modal team query has a finite bound on the size of one
   satisfying induced subteam whenever it is true. Bounds may depend
   on the query.
2. At every finite d the class has a uniform bound on the size of teams
   for which every proper deletion changes the d-spectrum.

For necessity take the maximum bound over finitely many characteristic
spectrum queries. For sufficiency repeatedly shrink while preserving
the spectrum. The result satisfies the original query and has size at
most the bound for its depth. [Profile.boundary](Profile.lean) checks
the finite-code equivalence. Query definability is the induction above.

For the narrower problem of comparing signed updates, associate to each
team the pair (its spectrum, the set of spectra of all proper subteams).
Call a pair recurring if it is realized at arbitrarily large sizes.
A depth-d comparison accepting spectra in A has an unbounded minimum
exactly when a recurring pair (x,Y) satisfies x ∈ A and Y ∩ A = ∅.
Indeed, a smallest accepted subteam has precisely this property. There
are only finitely many pairs, so some such pair recurs. Conversely every
realization of such a pair is already minimal. Profile.obstruction checks
the minimality equivalence for any budget. For the entire binder-free
comparison family restrict A to acceptance sets realized by translations
of the two updates at that depth. This restriction avoids assuming that
every modal query is a disagreement formula. The same test applies to
mutual assertability by adjoining coverage and exclusion queries.

This is an exact labelled, logical criterion. It is not a recognition
algorithm for recurring profiles of arbitrary infinite classes. Nor
does it turn unbounded tree-depth into a necessary condition for
unbounded gaps. Rebinding may generate new rows outside the input graph.
Using only the original row order for that language would miss the
two-register example on an antichain.

## 2   Mechanical folding and quantitative refinement

[Fold.lean](Fold.lean) encodes a rooted forest by a parent map with
self-parent roots and a depth strictly below h. Each vertex label in
Fin L records the atomic bits and two bit vectors specifying edges to
and from ancestors by distance. The theorem general allows arbitrary
ancestor-edge selections in either direction. A graph of tree-depth
at most h has precisely the needed host forest by definition of tree-depth.
Missing long edges are allowed. The ancestor map stays at the root after
arrival. Set edge bits beyond the actual depth to false.

Signature zero carries no information. At positive remaining height a
signature records the label and the set of child signatures one level
down. The key pairs actual depth with the signature at remaining height.
Choose one representative per root key. For every other row, choose a
child of the already chosen parent with that row's key. Equality of parent
signatures guarantees a child exists. Choosing globally by child key
alone is unsound since it might retain a child of a discarded parent.

The proof checks preservation of labels and parents, commutation with
arbitrary ancestor iteration and lifting of every descendant path.
The image with the induced edge relation is consequently a surjective
bounded-morphism image in both directions. The earlier Quotient.invariant
then preserves every query at every row. The theorem injection injects
the image into length-h lists of keys. For h=0 the only forest is
empty. The Lean proof treats the nonempty case.

A sharper count uses the actual reduced forest rather than all key lists.
Let T_j count all possible reduced rooted types of height at most j, and
N_j the sum of their sizes, taking L possible labels at every node.
Use the unconstrained type universe to upper-bound actual inputs.

    T₀ = N₀ = 0
    T₁ = N₁ = L
    T_(j+1) = L · 2^T_j
    N_(j+1) = T_(j+1) + L · 2^(T_j−1) · N_j     for j ≥ 1 and L ≥ 1.

Each child type occurs exactly once in half of all subsets. The image
contains at most one root per type and at most one copy of each child
type at a given parent. Hence it has at most N_h vertices. For L=2,
h=2 this yields 16 instead of the earlier product bound 24. At h=3
the two bounds are 4,608 and 12,800 respectively. These are counts
for the abstract palette. Encodings of particular orders constrain
which labels occur. The exact numerical recurrence and translation
from signed syntax into modal queries are paper proofs. The Lean
result starts with a labelled forest and a modal query.

## 3   Fixed-formula reduction

[Fixed.lean](Fixed.lean) replaces the abstract clause-selection premise
of Phase X with a directed system of four relational tests. The type
Row V separates the two clause copies from both signs of each variable.
An input uses clause indices 0 through last. Every variable has two
available tokens. Supplying unused tokens does not affect satisfiability.
The final clause returns to the first, including the single-clause case.

For any target sort T and producer relation R with no outgoing edge
from a target, add an unselectable dummy endpoint from each non-target.
The theorem padded proves that the Miss.filter condition becomes
precisely the existence of a selected target with no selected producer.
Two such tests enforce the entire clock. The third checks positive
clauses. The fourth first removes positive tokens and their selected
negative mates, then checks negative clauses against surviving literals.
Theorems clean_a and clean_n express the two required survival laws.

The fixed_formula theorem proves equivalence between a satisfying
valuation and a selected separating team in this relational normal form,
for every possible original value of Bad. A team lacking the A₀ trigger
cannot separate. With the trigger, avoidance of the two clock defects
forces B₀ and activates the original gate. The revised gate is always
empty. The proof thus covers even the case where the original Bad is
unrelated to the revised one.

This is a proof of the logical reduction after normalization. The native
Miss.filter from [Phase X](Miss.lean) has a Nat carrier. The row-valued
normal form needs a verified finite coding, a syntax compiler and a
theorem connecting the complete assembled formula to that normal form.
The complexity-class membership, polynomial resource bounds and the
machine-level many-one reduction are also outside this Lean theorem.
See [ComplexityX](ComplexityX.md) for the corresponding written proof.

## 4   Minimum destructive writes for table-driven generation

Fix one world, a finite nonempty target of partial rows and a domain
large enough to name all rows. Permit extensional tests, ordinary
disjunction, equality, fresh existential introduction and a distinguished
additional seed register that must finish at one common constant.
No projection of a varying hidden identifier is permitted. Empty output
is available by a false test. We count syntactic destructive occurrences,
not the number of input rows on which a write executes.

A finite target is recursively splittable if it has at most one row,
or some coordinate defined throughout has at least two values and every
value class is recursively splittable. This property is hereditary:
restrict each class, suppressing a split with only one surviving class.
It is preserved by attaching fresh decision trees below leaves.

**Claim in this generation model.** The minimum is zero for recursively
splittable targets and one otherwise, with the stipulated common seed.
The lower bound concerns histories starting at a single empty assignment.
A common constant neither helps nor prevents a split.

For fresh histories track the union of possible endpoints across signs.
A test partitions existing leaves. Negation exchanges labels. For a
binary update restrict the left tree to each cell and attach the right
trees at the corresponding leaves. Each input has a unique origin under
fresh writes. In the native fresh fragment the cells of a separated
input have incompatible endpoints across signs, and only the active
cell is used per leaf. A fresh existential introduces a value split.
If no positive descendant survives for an origin, its retained negative
or unknown endpoint is that original leaf. Otherwise the leaf is
replaced by its successful child tree. Deleting endpoints preserves
splittability. This proof assumes the separated fresh, no-overlap
fragment of [ElliottReach](ElliottReach.lean). It does not cover a
language with free union of independently run programs or hidden projection.

Conversely, traverse a finite splitting tree top down. At a node, test
the already assigned values along its path. Outside the path one
previous value differs, so a conjunction of strict path tests is false
even when later tests are undefined. Use a skip disjunct off the path
and introduce exactly the allowed values on the path. On the skip
cell the body must also be guarded by the path condition, preventing
a stray introduction there. Each leaf's remaining fixed coordinates
are then introduced in the same manner. To make this construction
syntactically globally fresh when paths use the same name would require
further restrictions. Freshness here is operational at the input to
each binding. In particular a skipped branch must not execute a
destructive binding on a row where the name is already assigned.
For this reason the zero-write sufficiency argument uses conditional
branching that evaluates only the selected branch. Ordinary eager
strong Kleene disjunction alone does not supply that operational
guarantee. For the narrower Linglib syntax the zero-write lower bound
and the following one-write upper bound remain applicable. The exact
zero/one criterion is for the explicit decision-tree generator with
branch-local evaluation.

For an arbitrary table use its seed index, then the optional column
instructions of [Phase X](PhaseX.md), each on a distinct fresh name.
Finally use the disjunctive reset and filter described there. These
instructions do operate in the eager fragment. [Generation.lean](Generation.lean)
proves the column invariant, freshness at a previously unused coordinate,
coverage by the disjunctive reset, removal of residuals by the filter
and exact output for an arbitrary indexed table covering the target.
It also proves that distinct comparable rows never arise from the
split certificates. The constructor-to-native translation and general
splittability induction are written arguments. For inputs containing
a distinct comparable pair, the native fresh-history lower bound and
the common-seed construction meet at one destructive occurrence.

The common column is important. An unaugmented target containing an
empty row and a distinct same-world extension violates the Isolated
invariant of [Boundary](Boundary.lean). It is unreachable in that
fragment even with destructive writes. Arbitrary literal targets in
that language consequently admit no universal finite write bound.

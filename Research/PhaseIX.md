# Minimum separating teams under changes of assignment semantics

Phase IX · [Phase VIII](PhaseVIII.md) · [Decision problems](ComplexityIX.md)

Fix a model and an input team S. Seek a subset T of S where the original
positive output is nonempty and the positive-priority output is empty.
Minimize the number of input rows, keeping the domain, worlds and predicate
interpretations fixed. The original interpretation here uses unguarded
possibility and ordinary strong Kleene conjunction. The revised one uses
Joint, including pruning on strict atoms. Both are formal choices.
[Free choice with anaphora](https://doi.org/10.3765/sp.18.2) allows
reassignment on p. 16, specifies domain inclusion in Definitions 3.3–3.4
and discusses overlap on p. 24. It does not impose Joint's shared-ancestor
invariant. The examples below test that added invariant. They do not settle
the interpretation of English free choice or refute the authors' examples.

## 1   Exact girth, including the native formula

Use H from [Phase VIII, §4](PhaseVIII.md), with one world, two assigned
registers and value-preserving descent. Construct the graph on diagonal
values i present in S. Include i → j for i ≠ j when (j,i) belongs to S
and both vertices are present. For every natural budget b, including zero,

    some successful T ⊆ S has |T| ≤ b
      iff some directed simple cycle has 2·length ≤ b.

Consequently the minimum equals twice directed girth, with infinity on
acyclic inputs. [Girth.exact_budget](Girth.lean) checks both directions.
A circuit is a nonempty finite vertex set with a chosen successor for each
vertex and no proper nonempty successor-closed subset. Girth.connected
proves transitivity of iteration. Following a successor from any vertex
eventually returns to the start, since its successor reaches the start.
The first return visits every vertex by closure and repeats none before
returning. Conversely a simple directed cycle admits no proper nonempty
closed subset. Chords in the ambient graph are irrelevant.

The lower bound extracts a minimal invariant set from selected first
coordinates, choosing one required off-diagonal per vertex. The upper
bound packs the cycle as two disjoint injective images. This handles
additional pairs whose second coordinates lack diagonals.

[Correspond.lean](Correspond.lean) uses native Possibility Unit Bool (Part Nat).
Its encoding sends (i,j) to the row assigning i at false and j at true.
Order on these rows is equality. The Sim relation transports both output
sets for every input team, including infinite teams. It also transports
failure by lower closure. Proofs cover native pred2 equality, exists_ on
truth at either register, negation, all five negative conjunction cells,
positive sequencing and the unguarded modal clause on native states.
The modal clause is defined here. The other constructors come from Linglib.
Correspond.native composes these proofs for H. Correspond.all_subsets
recovers every native subset of an encoded finite input and row injectivity
follows from order. Correspond.native_budget transports the budget theorem.
Cycle.impossible already rules out certified success for any two scopes.

This closes the earlier correspondence gap for H. Arbitrary initially
undefined registers, arbitrary existential bodies and other languages
are outside this simulation. The carrier permits partial assignments,
while its two input coordinates in this theorem are always defined.

## 2   What is the minimum amount of rebinding?

The answer depends on the input class. Count an occurrence when its binder
writes to an already assigned register. In this section all initial rows
have exactly x assigned. Let n ≥ 2. Use values 0 through n+1 and rows
x=0 through x=n. Predicate A holds below n. Let R contain the cycle
i → (i+1) mod n for i<n, plus 0 → n and n → n+1. Use

    Q = A(x) ∧ ∃z (x=z ∧ ∃x R(z,x))
    F = □Q ∧ ◇¬A(x).

There is one fresh write and one rebound occurrence. Neither the signature
nor the formula grows. Here □ abbreviates negated possibility of negation.

On any subteam the last test demands the terminal input n. Under value
preservation the box demands a producer j<n for each selected i, with
R(j,i). Indeed the equality test copies j into z before overwriting x.
Input n forces 0, which forces n−1, and continuing forces every row.
Conversely all rows suffice. [Threshold.one](Threshold.lean) checks this
closure argument for every n.

For Joint, on any input containing n, the false-true cell of Q includes
(z=n,x=n+1). The positive output only has z<n, and no input row has
x=n+1. This negative output survives pruning as an orphan, so guarded
necessity fails. On inputs omitting n the final test fails. Under
domain-only descent the original box needs just one selected producer,
leaving a two-row minimum. These formula-to-closure arguments are paper
proofs. [phase_ix.py](phase_ix.py) checks all subsets for n=2 through 6.

### Why zero fails on uniform fresh inputs

Here is a finite-support argument for the specific interpreter in
[bilateral.py](bilateral.py), with finite input, extensional atoms,
world-preserving updates and a fixed expanded formula. Assume a common
initial domain per world and that no binder overwrites a value on any
execution path, including negative and failure cells. One sufficient
syntax gives each binder a distinct name outside the initial domains.

For value descent, keep a row's initial world and initial assignment as
its origin. All later rows project to exactly one origin. Within a world
two origins differ on some immutable coordinate. Neither extension,
equality nor a shared current ancestor relates outputs of different
origins. With the global and per-world Boolean decisions frozen, every
intermediate set decomposes as the union of independent origin contributions.

To see the last statement, unroll evaluation of both interpretations.
Atoms, random assignment, unions and swaps act separately. For conjunction
include all three calls of the second operand. Failure, local guards and
shared-ancestor pruning inspect only one origin. A local existential test
on a singleton depends only on that singleton and the fixed model.
World-pooled denial reads two per-world existence bits. Modal disjunction
and the negative gate read nonemptiness bits. Possibility reads positive
nonemptiness and the absence of an uncovered row. Uncoveredness is local
once the preceding bits are frozen. Include both final success bits.
Each call outside the singleton tests contributes a fixed number of bits.
No quantification over singleton calls needs a global bit.

Let G be the number of global existence queries and W the number of
per-world query templates in this finite trace, counting absence by its
underlying existence query. Retain one witnessing origin per true global
query and one original row if needed. In each retained world retain one
origin per true world query. At most (G+1)(W+1) rows result. Induction in
evaluation order preserves each bit in retained worlds. False existence
queries remain false by restriction of the frozen origin contributions.
True queries keep their witnesses. This proves a formula-dependent bound,
with no optimal constant claimed. Together with F it makes one rebound
occurrence minimal for this uniform, value-preserving setting.

## 3   No binders at all on heterogeneous partial inputs

The previous argument breaks when partial inputs themselves serve as
shared ancestors. The following construction uses three strict unary
tests P_k, true on value 1, false on 0, undefined on an unassigned
register. Compare the two readings of

    B = ¬((□P₀ ∧ □P₁) ∧ □P₂).

Take n a positive multiple of three. Indices wrap modulo n. Introduce
a link row L_i holding just tag i and a vertex row V_i holding tags
i−1 and i. V_i also assigns register i mod 3 the value 0 and register
(i−1) mod 3 the value 1. All other coordinates are undefined.

Two tag implementations matter.

* Under value descent use three extra registers. Tag i writes value i to
  tag register i mod 3. The two tags in a vertex always use distinct slots.
  This needs six registers total for all n.
* For domain inclusion use a separate register for each tag and give every
  tag the same value. This grows the ambient stock of assigned names.
  Only the same three predicate registers occur in B. On these rows
  domain inclusion and value extension agree. Distinct vertices have
  distinct equal-size domains, and a link lies below exactly its endpoints.
  Every intermediate row is an input row, since all operations are tests.

For k=i mod 3, V_i is a negative P_k row. The only possible selected
ancestor shared with a positive P_k row is L_i. Indeed L_(i−1) also lies
below V_(i−1), which is undefined at k. The vertex itself extends only to
itself. The other endpoint of L_i is V_(i+1), positive at k. Thus pruning
removes this negative exactly when both L_i and V_(i+1) are selected.

The negative sign of each box reports existence of a negative atomic
output. For state tests the negative sign of ordinary conjunction is the
union of negative signs, even when a test is undefined. Certified test
composition retains that identity. Therefore original B succeeds iff
a vertex is present. Revised B succeeds iff a selected vertex lacks
its link or its successor. A discrepancy forces all n vertices and
all n links. Conversely all 2n rows separate the readings.

[BoxTests.lean](BoxTests.lean) checks the native test laws.
[Blocks.separation](Blocks.lean) proves this equivalence for any Layout
meeting the two explicit incidence hypotheses. [Threshold.zero](Threshold.lean)
checks cyclic propagation. The concrete tag encoding and domain-order
argument above are paper proofs. [partial_ix.py](partial_ix.py) exhausts
all subsets for n=3 and n=6 in both encodings. For the domain version the
original run uses domain inclusion and the revised run uses native value
extension, equivalent on this input family.

This is unbounded separation with zero quantifiers, even under a
fresh-binders-only rule. It depends on heterogeneous domains, on allowing
undefined strict tests and on pruning atoms. The original formula has
overlapping atomic ancestry even before modal embedding. Neither version
constitutes evidence that speakers accept such information states.

### Fixed domain vocabulary under domain-only descent

If both readings use domain inclusion throughout, and the number d of
registers varying in a world is fixed, the same finite-support proof
works with a modification. Store per-world existence for every intermediate
set and every exact domain pattern (at most 2^d patterns). A common
immutable background domain in a world is harmless. Subsistence is a
lookup over supersets. Shared-ancestor blocking is a lookup over input
patterns included in both output patterns. All constructors here are
domain-extensive relative to some input of the call. Hence any exact
positive-negative collision is already covered by shared ancestry.
Local singleton tests remain intrinsic. With these bits frozen, contributions
again restrict by origin, even when several origins produce the same row.
This bound applies to the domain-order analogue of Joint, not a mixed
comparison that still uses unrestricted value-sensitive pruning.
The growing tag stock in the second encoding is consequential.

## 4   Reproduction and limits

Run `bash Research/check_ix.sh` from the repository root with the pinned
toolchain and the same export tools as Phase VIII. Run
`python3 -B Research/qbf_ix.py` for the extra quantified regression.
The clean local build used cached dependencies with local manifest paths.
The 41 named roots exported 6,074 declarations. Lean and Nanoda accepted
them. Nanoda reported one axiom pretty-printing diagnostic. The separate
export audit found only propext, Classical.choice and Quot.sound.

| Check | Count |
|---|---:|
| Directed-girth minima against subset recurrence | 65,536 |
| Single-occurrence output comparisons | 744 |
| Partial subteams checked against both readings | 8,320 |
| Two-table translations | 1,024 |
| Vertex-cover reductions | 63 |
| Quantified regression cases | 1,024 |

These counts describe different test units. None is a human review or
a population sample. No upstream change is proposed here.

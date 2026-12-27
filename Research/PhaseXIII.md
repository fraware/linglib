# How many values must one overwrite?

Phase XIII · [Native scope](NativeXIII.lean) · [Ring](RingXIII.lean) · [Binary bound](Stars.lean) · [SAT](NativeSAT.lean)

## 1. Which interpretation is being compared?

There are three existential denials in this investigation. They agree on
some of our examples and disagree in general.

* [Elliott and Sudo (2025), (45)](https://doi.org/10.3765/sp.18.2)
  evaluate the pooled scope, retaining a parent for denial if its world
  occurs negatively and has no positive occurrence.
* [Linglib's exists_](../Linglib/Semantics/Dynamic/Bilateral.lean)
  evaluates the pooled scope and checks its two lower closures at the
  parent. Extension preserves previously assigned values.
* [Joint](Joint.lean) recomputes the scope on each parent's random fibre
  for candidate denials, then prunes against pooled positive descendants.
  This is a research proposal on the fork.

For two same-world rows x=0 and x=1, bind fresh z and test x=0.
The world rule denies neither parent. Native and Joint deny the second.
This control in [ternary_xiii.py](ternary_xiii.py) guards against
silently identifying the clauses. Earlier Python runs labelled original
used world denial. The new native flag changes existential denial at
every recursive call. In the ternary experiment all three modes use
value descent for other operations. The world mode isolates (45), not
every convention of the paper.

## 2. A threshold of three for a single uniform reset

Start with pairwise incompatible distinct possibilities. Fix one seed
register. Count the different pre-reset entries in that register, counting
an absent entry as one value if permitted. Replace its contents everywhere
by a common constant. Observe the resulting induced assignment order by
a fixed finite palette of point labels, Boolean operations, existential
moves up or down (reflexive) and global existence. Labels are stable
under restriction. A query observes the post-reset state only.
Subteams are chosen before the reset. We ask for a uniform bound on the
size of a smallest satisfying subteam whenever one exists.

**Theorem, written proof with checked components.** Two old entries
suffice for a uniform upper bound for the entire observation language.
Three admit unbounded witnesses even with one fixed signed comparison
of the form below. This counts distinct old entries, not the entity
domain size, number of rows, or number of binders. General programs
with arbitrary earlier observations or further writes are outside this
upper bound.

### Why two are bounded

Let p and q lie below r after erasure and have the same old seed.
Restore that seed on r. The restored row extends both original rows,
forcing their equality by incompatibility. Thus a principal downset
contains at most one distinct image per seed value, including the top.
With two values each row has at most one strict ancestor. Every component
is an isolated point or a star directed from a minimal point to its leaves.
[Stars.restore, same, star and reset_order](Stars.lean) check these order
arguments on Linglib possibilities. If several parents have the same
image, select one representative per retained image.

With L ≥ 1 freely assigned labels, the exact worst-case size for preserving
all such modal observations is

    K(L) = L (2^L + L 2^(L−1) − 2).

A monochromatic component folds to a singleton. For root label r retain
one copy of each set S of leaf labels containing at least one label
different from r. Keep one leaf per label and one component of each type.
Duplicate leaves map to their retained counterpart. Each deleted star
maps to the retained copy of its type, with monochromatic stars mapped
constantly. This surjection preserves labels, edges, and lifts moves
in both directions, including at a collapsed singleton by reflexivity.
Global existence is preserved by surjectivity. For each r the count is
one singleton plus the sum of 1+|S| over all subsets except ∅ and {r}.

For sharpness take all canonical components together. A root with a
differently labelled successor is detectable by a single upward test.
A leaf is recognized by failure of that test and the presence below it
of such a root. Specify each root's label and exactly which leaf labels
it sees, including its own label when present on a leaf. Specify each
leaf by its label and root type. The remaining points have neither a
distinguishable root below nor a differently labelled successor. Require
each singleton label there. A conjunction of global existence tests for
these disjoint descriptions forces K(L) rows. Realize the components in
one world using a common component identifier at each root and leaf,
a distinct extra leaf coordinate value for each leaf, and old seeds 0
for roots and 1 for leaves. These preimages are separated. The bound is
sharp for arbitrary point labels. Strict predicates with persistent truth
along extension might impose a smaller palette of realizable patterns.
The lower bound uses queries of unrestricted size for each L.

### How three escape the bound

Use n a positive multiple of six. In world 0 take stations V_i and
segments L_i from i to i+1 modulo n. Their respective seeds are 0 and
1+(i mod 2). World 1 contains one anchor with seed 0. Two tag registers
a,b store even and odd segment indices. Each station records both incident
tags. Each segment records only its own. Stations record outgoing 0 in
role i mod 3 and incoming 1 in role (i−1) mod 3. Other roles are absent.

This team is separated before reset. Within each seed, stations differ
on an incident tag and segments of a common parity differ on their own
tag. Different seeds conflict directly. A fresh history generates it
from one empty assignment per world. First choose the seed, then the
even tag for stations and even segments. Choose the odd tag for odd
segments and either neighboring odd tag for stations. The pair determines
the station uniquely. Fill each of three role registers by the appropriate
test of that pair. Each optional introduction uses

    ¬active ∨ ∃field (active ∧ body).

The inner guard matters with eager disjunction. Off the active cell it
prevents a stray success. On the active cell each row has at least one
permitted value. All six steps cover their inputs positively. The tests
are binary tables computed from parity, adjacency and orientation.
The history has fixed syntax. The table entries vary with n.

Use the three-box B of [Phase XI](PhaseXI.md), R = ∃seed(seed=0) and
the diagnostic of [Phase XII](PhaseXII.md). On the pooled extension
each date forms a disjoint copy. After R, distinct stations have a shared
selected ancestor precisely through a selected incident segment.
A station's own negative role has a positive neighbor only at its
successor. Deleting its denial thus needs both its outgoing segment
and the next station. One selected station and absence of exposed
denials force the entire ring. The anchor is necessary for the world
split. The minimum exclusive reversal is exactly 2n+1. Retaining the
old seed prevents all these collisions. The bound counts subteams of
the generated input, not initial worlds.

The observable part after erasure belongs to the language above.
For each role, an exposed negative is a negative point with no selected
ancestor that has a positive successor for that role. The old hit is
existence of a negative, and the world split uses one extra Boolean
label. Identical date copies have the same reports. With an arbitrary
separated input, binding a fresh date before reset also preserves
separation. The binary upper bound applies to this diagnostic by
retaining a preimage per modal representative in a single copy and
replicating the retained rows across dates.

## 3. Native proof boundary

[NativeXIII.root](NativeXIII.lean) proves an equivalence on any nonempty
team with a fresh outer variable and nonempty entity type. It compares
the exact pair of signed outputs (full extension, empty) and (empty,
input) with three conditions on the extended team. Both world types
must occur, the old inner positive must be inhabited and the revised
inner positive must be empty. It derives the singleton negative update
internally by the native conjunction and Joint denial laws. This removes
the three independent scope assumptions of FibresXII.minimum.

[RingXIII.minimum](RingXIII.lean) instantiates the three-box expressions,
applies a common positive reset, and deduces the cyclic condition on all
selected vertices and links. Its Layout hypothesis states the atomic
negative rows, their containment in the team and the shared-ancestor
relation on date copies. The proof uses a world test P and its complement.
The interpreter uses Open(z) constant by world, equivalent on the total
date fibres used here. On the revised side the proof prunes the reset
as a unit. The interpreter constructs a Joint existential. Both have the
same positive map, which is all the inner possibility requires for this
result. The proof does not identify their negative maps. Constructing
Layout from the six-step history and proving its precise cardinality in
Lean remain open. The concrete calculation above and the finite order
checks supply separate evidence.

## 4. A native reduction over arbitrary subteams

[NativeSAT.subteam](NativeSAT.lean) quantifies over every subset of
a native input set proved finite by finite_inputs. It establishes
equivalence of monotone SAT with existence of a subset having inhabited
old positive and empty Joint positive. The world type is Unit, the two
registers have type Bool, and entities are natural numbers. The variable
set is Fin m and the indices of clauses are 0 through last. The paired
constructors build both interpretations of the same expression. The
shape is constant as the predicate tables vary.

The four defect tests now use the native Miss.filter theorem, including
the nested conflict test. The final gate uses a smaller trigger than
[Phase X](ComplexityX.md). Test x=1, bind x again with a tautological
scope, and call the result Q. On a selection containing code 1, every
selected input has a positive Q descendant because the reset reaches
all values. Any B code also produces a negative Q output through
the denied left cell. Thus □Q and ◇¬Q both succeed under the old
operators on the needed selections. Joint's corresponding gate is
empty by disjointness. No assumption on the old defect report is needed.

This is a native semantic reduction. The infinite Nat binder is still
present even though the input team is finite. A completely formal
complexity theorem would also connect the predicate definitions to
finite tables, prove the binder restriction, and verify polynomial
construction, membership and source hardness in a resource model.
The finite tests include an empty clause, opposite unit clauses, signed
units and a mixed pair of monotone clauses. They compare selection
truth with the full signed implementation's positive comparison and
check existence separately by Boolean valuation search.

## 5. Effective restricted classification

A tractable presentation of the generated family permits a finite
control graph with q states, an initial state and final states. Each
edge appends a block of six fresh stations and links. Accepting walks
of positive length b permit the canonical ring of size n=6b and all
its subteams. This restricts lengths only. It does not characterize
arbitrary assignment orders.

The supremum of finite minima is unbounded iff some accepted walk
has length in [q,2q). Such a walk repeats a state and its loop pumps.
Conversely take a shortest accepted walk of length at least q. Among
its first q+1 states there is a repetition of distance at most q.
If its length were at least 2q, deletion would contradict minimality.
Otherwise the maximum is 12b+1 at the largest accepted positive length
below q, with zero used when none exist. [policy_xiii.py](policy_xiii.py)
implements the scan and compares it with cycle reachability and path
enumeration. This is a direct finite automaton argument, with no
novelty claim for the pumping step.

## 6. Linguistic assessment

[Elliott and Sudo, p. 16, fn. 12](https://doi.org/10.3765/sp.18.2)
explicitly permit destructive assignment and discuss the alternative
of binding only at an undefined register. Their discussion concerns
the predictions of their analysis. Our threshold concerns a different
comparison that introduces Joint and varies a contextual witness budget.
It does not refute their claim about the examples they study.

[Charlow, Where is the destructive update problem?](https://simoncharlow.com/papers/DESTRUCT.pdf)
challenges the inference from an overwrite in one representation to a
defective empirical prediction of the theory. His discussion of
referent systems also distinguishes destroying a naming link from
losing access to a value. [Variable Handling and Compositionality](https://doi.org/10.1007/s10849-019-09294-3)
examines the overwrite issue across representational frameworks.
These sources motivate a stronger control than comparing old and new
record numbers alone.

In a paired library task, vary whether a replacement code retains a
crosswalk to original records. Keep the final displayed numbers and
copy reports identical. Test independent recovery of the original
records in a separate group to avoid priming retrieval in the main
judgment task. Cross the manipulation with presence of the unresolved
record. Include retention and add-a-field controls from Phase XII.
Ask separately about truth, explicit denial, missing reference and a
continuation identifying the earlier copy. The competing account with
a persistent accessible identifier predicts retention-like behavior
after superficial relabelling. Joint with actual erasure predicts
selective denial only when a shared ancestor is available. If loss of
the crosswalk raises reference failures alone, the proposed signed
mechanism lacks support. A model must also motivate the scope of the
reset under possibility. A batch rename in the preceding discourse
places it elsewhere. Distinguish those readings before pooling responses.

This is an experimental proposal. No human judgments, expert endorsement
or priority claim follow from the Lean proofs or the literature check.

## 7. Verification ledger

From the repository root with Lean 4.37.1, the pinned dependencies and
Python 3.10+ run

    bash Research/check_xiii.sh
    python3 -B Research/incidence_xiii.py
    python3 -B Research/policy_xiii.py
    bash Research/check_xi.sh --xii

The recorded native build compiled the pinned Linglib dependency closure
directly with the matching Mathlib cache and LEAN_PATH. It did not build
the entire repository. The replay script also supports a Lake build of
Bilateral. The audit exported 40 new theorem roots. Lean accepted the
export and Nanoda checked 4,531 declarations with zero type errors and
one diagnostic printing axioms. The axiom list contained only
Classical.choice, Quot.sound and propext.

* 84 full sentence evaluations for n=6 across three readings, reset and
  intact, and the full input plus each one-row deletion. Complete signs
  were checked on the full input, positive sets on deletions.
* 16,384 masks across intact and erased order checks at n=6. The order
  calculation skips masks immediately lacking an anchor or station.
  Parent sets were also checked at n=12, 18 and 60. These checks use
  generated rows, not a full interpreter run on every mask.
* 356 finite SAT subteams. Modal refinement distinguished the predicted
  number of types for palettes of sizes one through eight.
* 12,420 control graphs with start and final choices through three states.
  These are exhaustive labelled configurations, not independent samples.

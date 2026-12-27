# When does a dynamic disagreement have a small witness?

Fork research note, Phase VIII. [Previous results](PhaseVII.md) · [Prior-art screen](PriorArtVIII.md)

Fix a model and a finite input S. Measure the **least number of distinct input rows**
in a subset T of S where two specified positive updates disagree on success
(nonempty output). The direction of disagreement matters. Worlds, lexical facts
and domain stay fixed. This differs from minimizing a model over all structures,
counting generated assignments, or timing a decision procedure.

The sharp static-split bound survives compilation to native tests. In the
larger language there is **no finite bound in the four proposed syntactic
parameters**, even with one world, equality, two registers and modal depth one.
The latter statement concerns the original-positive / certified-empty direction.
It uses value-preserving descent. The opposite direction in the static result
uses a different pair of leaf tests. These results do not settle the reverse
direction for general formulas or identify a natural-language disagreement.

## 1   Native abstraction

For a fixed scope, regard a native bilateral update as two relations on queries
(s,i), asking whether i is an output from s. Include candidate outputs outside
s. Put an edge from (s,i) to (s,j) when i=j or some p in s extends to both
i and j. Equality handles orphan outputs. The second clause handles distinct
extensions of the same input. Checking diagonal pairs alone would miss this
second source of inconsistency.

[Abstract.lean](Abstract.lean) proves the following statements for arbitrary
small native world, register and entity types.

* **certified** identifies exactly the updates admitting a Joint.Model
  certificate. Positive and negative decisions never occupy opposite ends
  of an edge. This includes the empty input.
* **abstraction** fixes arbitrary observations a(s,i), b(s,j) with reflexive,
  transitive evidence orders. An update is certified and monotone on observed
  comparisons iff it is recovered pointwise from upward predicates F,G with
  G contained in the polar of F. Here K is the image of the edge relation.
  An observation y belongs to the polar when no extension of y is K-related
  to a positive hit. Indexing the old factorization by edges supplies soundness.
  The diagonal edge at every query recovers every decision, proving completeness.
  Taking identity observations and equality orders covers arbitrary certified
  updates. Restricting observations imposes a real invariance condition.
* **distinguish** proves equality of native signed runs iff all singleton
  continuations agree on success after the update and its sign reversal.
  Sequencing implements the continuation. This is full observation at the
  native interface. Singleton probes inspect a whole possibility. Definability
  by the paper's object language is a separate question.

## 2   Which repairs preserve free choice?

Use the fresh-register, inhabited-domain experiments of [Anaphora](Anaphora.lean)
and [Dual](Dual.lean). Write a for existential introduction of an R-object and
b for the test B of that register. The common target is success of possibly
not-a followed by possibly (a then b). Let d replace the outer disjunction of
not-a and b, and c the outer conjunction of a and not-b. The measured outputs
are those of possibly d and possibly not-c.

[Policies.both_fc](Policies.lean) proves a necessary and sufficient condition
for **every certified pair** d,c at every fresh input. On a nonempty input with
a successful target, d must retain some positive row and c some negative row.
On a nonempty failed target, both corresponding pools must be empty. Empty
inputs put no constraint on the pools. The statement uses the reference
alt and gated pools, linked to the common target by free_choice and
dual_anaphora. Equality here is equality of the modal output sets, since
possibility returns its input or the empty set. The unmeasured signs remain
subject to coherence. There is no assignment-level duality conclusion.

For an explicit construction of the whole solution family use the following steps.

1. Choose upward positive decisions. Impose raw permissions if desired.
   Require a hit in each required positive pool and exclude observations in
   failed positive pools. For unconstrained signs take no test indices.
2. Remove from negative permission everything outside the positive polar.
   Also exclude observations occurring in any failed negative test.
   Keep y exactly when **every** greater or equal observation passes these
   restrictions. Call the resulting set G.
3. Feasibility for that positive choice is equivalent to G meeting every
   required negative pool. All solutions for it are precisely the upward
   subsets of G meeting each such pool. Vary the positive choice over step 1.
   The construction applies to infinite spaces and shared decisions.

[Uniform.classify and feasible](Uniform.lean) prove the pool criteria.
Use the observations of all candidate rows at a tested live input as its pool.
For multiple operators take tagged observations and the union of their conflict
edges. Identifying tags forces common decisions. With identity observations,
fixed positives and deletion from raw negatives, **envelope** identifies the
largest coherent pool exactly with Joint.prune. Every subset is coherent.
For example two safe distinct negative rows at one required input admit
either singleton if no other constraint applies. Their intersection fails.
Coherence and these FC observations alone do not pick a unique repair.

The characterization fixes the observation interface and the reference
target. It classifies outer update denotations, including instantiations of
uniform policies. Changing the compositional rules inside a, b or the target
changes the tests. Agreement here does not guarantee substitution in arbitrary
continuations, as the singleton observation theorem explains.

## 3   Translation and reconstruction

[Compile.lean](Compile.lean) treats the entire static partition fragment
F ::= gate | split(A,F,F), for world predicates A. A split sequences two
possibilities, each testing a world restriction followed by its child. The
second test sees the original input whenever the first succeeds.
The compiler filters a list presentation by A and its complement and
recursively builds a Nested.Tree. The theorem **translate** applies to
any native leaf with the stated success specification false on empty input.
This last hypothesis matters for abstract native updates that create outputs
from empty inputs. **recover** proves that every Within pruning flattens to
an input subset whose recompilation is exactly that tree, with length equal
to its cost. Lists allow duplicates, so length upper-bounds distinct rows.

**small** instantiates the result with the two fiber predicates as native
tests. Both demand a reader and a successful continuation. One additionally
demands a nonreader row, the other a whole world with no reader. The theorem
starts from those reduced leaf conditions. It does not derive arbitrary lexical
predicates on rows from the primitive native binder.

For L leaves an existing gap has a witness of at most 2L+1 rows. This is
linear in expanded binary syntax (2L−1 nodes counting gate and split) and
at most 2·2^d+1 at split depth d. To realize sharpness for any shape, give
each leaf two private worlds selected by ancestor predicates. In one world
put a nonreader and a reader missing B. In the other put a reader satisfying
B. Each leaf needs the nonreader and successful reader. Some leaf needs the
third row to block the empty-world condition. Choosing these rows suffices.
Use distinct total register values for the same-world pair. This general
shape construction is a paper proof. Nested.sharp_bound checks balanced
trees in Lean. Counting shared subexpressions as single nodes changes size.

## 4   One formula forces an arbitrarily large subcontext

Use the (61) conjunction cells, value-preserving descent and random
reassignment. Write A for x=y and box for negated possibility of negation.

    Q = A ∧ ∃y ⊤
    U = ¬A ∧ ∃x ⊤
    H = (□Q ∧ □U) ∧ ◇¬Q

With box expanded, atoms and truth of size one, and one node per connective
or quantifier, H has 23 nodes (4 for Q, 5 for U, then 7+8+6+2).
Modal and binder depths are one. There are three binder occurrences on
two already assigned registers and zero quantifier switches on any path.
No parameter of H mentions n.

Take the 2n rows D_i=(i,i), E_i=(i+1 mod n,i), for n ≥ 2. Descent on total
rows is equality. Q positive resets y on diagonals. U positive resets x on
off-diagonals. Q negative resets y on off-diagonals via the false-true cell.
The reset has no negative output and retains its source as a possible output,
hence no failure. For T contained in the ring the three tests say respectively

* every x appearing in T has its diagonal in T,
* every y appearing in T has an off-diagonal with that y in T,
* T has an off-diagonal.

Thus a selected diagonal forces E_i, which forces the next diagonal.
The final test starts the chain. Conversely the full ring passes.
[Rebind.exact_size](Rebind.lean) derives this starting from signed operations
on total pairs with Nat as domain. [Cycle.minimal and count](Cycle.lean)
prove minimality and a bijective enumeration by Fin n × Bool. No assumption
that the reassignment domain ends at n is needed.

In Joint, □Q succeeding on a live state entails that Q has no negative
output. Both boxes are tests. The last possibility then fails.
**Cycle.impossible** proves this natively for any two certified scopes.
The original side uses the specialized relational interpreter. The
isomorphism from total pairs to native partial possibilities has not been
mechanized. The finite Python test uses domains of size n.

Thus even a fixed syntax tuple has unbounded worst-case witness size. In
terms of ambient row count m the trivial m upper bound is attained for every
even m ≥ 4. For odd m add a lone diagonal on a fresh coordinate. No passing
subset contains it, giving m−1. This yields linear worst-case growth.
The four-row instance already separates the readings if one is free to
choose a new model. No lower bound on unrestricted satisfiability follows.

## 5   Controls and replication

Elliott & Sudo explicitly allow reassignment (p. 16). Definitions 3.3–3.4
state domain inclusion. With that reading the two boxes only need one
diagonal and one off-diagonal in this world. Two rows suffice. With fresh
binders and value preservation, the boxes demand incompatible properties
of every row. With (132) inside Q, the second negative contribution is empty,
blocking the final possibility. Local existential denial alone leaves H
unchanged. The result isolates a formal interaction. No judgment study
establishes that speakers use this binding pattern.

Run `bash Research/check_viii.sh` from the repository root with the pinned
Lean environment, Mathlib cache, leanexport, leanchecker, nanoda_bin and
Python 3.10+. The script builds prerequisites, compiles into a fresh path,
checks the 23 new theorem roots and exported dependencies and runs
[phase_viii.py](phase_viii.py). Six variants compare **whole positive sets**
on all 512 subteams of the 3×3 square and 16+64+256+1024 ring subteams,
including empty inputs. These are 11,232 checks with overlapping test
populations. The interpreter is a cross-check, not an independent human review.

## 6   Exact minimum on arbitrary finite pair inputs

For H the optimum is computable directly. Given any finite team S of total
pairs in the same one-world semantics, form a directed graph on values i
with (i,i) in S. Draw i → j for every (j,i) in S with distinct endpoints
in the graph. The least successful subteam has **twice the directed girth**
rows. An acyclic graph means no success.

Proof. Take any successful T. Its selected diagonals form a nonempty vertex
set by the first and third clauses of Cycle.closure. By the second clause
each selected diagonal (i,i) needs some selected (j,i) with j distinct from i.
The first clause forces (j,j). Thus every selected vertex has an outgoing
edge to a selected vertex. Following edges until the first repetition produces
a simple cycle. Each cycle vertex costs a distinct diagonal, and each cycle
edge a distinct off-diagonal. This proves the lower bound even if T also
contains pairs with second coordinate outside the selected vertices.
Conversely take just the diagonals and edges of a shortest cycle. Every row
has its x diagonal and its y supported by an off-diagonal. There is at least
one off-diagonal. This proves the upper bound.

This paper proof strengthens the Lean ring result. The general graph theorem
is not mechanized. [girth_viii.py](girth_viii.py) performs breadth-first
search from each vertex in O(|S| + |V|(|V|+|E|)) expected time with hash
tables. Run `python3 -B Research/girth_viii.py` separately. It checks all
65,536 subsets of the 4×4 square against a recurrence minimizing the Lean
closure criterion over one-row deletions. This checks the graph reduction
independently of the search algorithm. It shares the reduced semantic
criterion, unlike the signed interpreter checks in section 5.

# Coherent modal decisions and the size of separating contexts

Phase VII, fork research supplement. The [source paper](https://doi.org/10.3765/sp.18.2)
is Elliott & Sudo (2025). Equation numbers below refer to that paper.

**Compatibility result.** Positive sequencing, positive Egli equivalence,
binding into a subsequent test, and the specified free-choice inferences
are jointly satisfiable with disjoint signs at every input ancestor.
A model witnessing this fact gives priority to positive continuations.
Retaining all negative cells of (61) would reintroduce the [Phase VI
obstruction](PhaseVI.md). The change in negative support has consequences
for embedded expressions.

**Size result.** For a static partition into L leaves, there is a sharp
2L + 1 bound on the number of input rows needed to separate the two
positive tests specified below. In particular there is no constant
bound independent of nesting depth.

## 1   Which observations suffice?

[Polarity.lean](Polarity.lean) treats an externally static modal operator
row by row. Let Z contain all live queries (scope, information state,
input point). A positive decision observes a(z) in preorder A. A negative
decision observes b(z) in preorder B. The orders describe increases of
evidence for the respective signs. Write K(x,y) when one query realizes
both observations. A coherent operator never retains the same input
point at both signs. Leaving a point undecided is allowed.

Define the polar of the positive accepting set P by

    P⊥ = { y | for every x in P and d ≥ y, K(x,d) is false }.

The quantifier over d is essential. An affirmative denial at y commits a
monotone policy to denial at each extension d.

* **Representation.** Decisions on Z that respect the two observation
  preorders and never coincide are exactly the pullbacks of two upper sets
  P and N with N contained in P⊥. To construct a representation, take
  upward closures of the observations of accepting queries. Their pullbacks
  recover the original decisions by monotonicity and reflexivity.
* **Fixed affirmation.** For an upper set D of permitted denials, the
  greatest compatible upper set of denials is D intersected with P⊥.
  This is a relative result for fixed observations, orders and permission.
* **Joint maximality.** The coherent pairs maximal under simultaneous
  enlargement are precisely mutual polars, with the converse relation
  on the other side. There need not be a unique maximal pair.
* **Information obstruction.** If all pairs of observations are realizable,
  any positive hit prevents a nonempty independent denial policy. Sharing
  the positive-hit bit with the negative policy is one way out.

Equality preorders include arbitrary observation-invariant decisions.
Taking both observations to be the whole query is formally possible and
gives little explanatory information. The restriction on accessible
evidence is what makes the result useful. The order-theoretic construction
is related to familiar Galois polarities in [formal concept analysis](https://outrata.inf.upol.cz/publications/Out_Habilitation.pdf).
No priority claim is made for that mathematics.

## 2   One model with all four properties

[Joint.lean](Joint.lean) uses native Linglib bilateral updates. A certified
update has disjoint output sets and no input point with descendants of
both signs. Descendants preserve world and previously assigned values.
For a raw update with outputs P and N on s, retain P. Remove from N every
member of P and every b for which there are i in s and a in P with
i ≤ a and i ≤ b. The remaining set is greatest under inclusion subject
to both separations, the prescribed positive update and the original
negative upper bound. This is a pointwise construction on output sets,
distinct from the observation preorder in section 1.

Negation swaps certified signs. Atomic evaluation, existential introduction,
sequencing, modal disjunction and possibility return certified updates.
Thus closure holds under arbitrary finite compositions of these operations.
The argument takes place on a carrier of certified updates. There is no
claim here of a translation of unrestricted natural language.

* The existential uses singleton evaluation for denial as in Phase V.
  Its positive update still extends assignments and evaluates the scope.
* Positive conjunction is composition. For arbitrary certified f and g,
  (∃x f) ∧ g and ∃x(f ∧ g) have identical positive updates by associativity.
* Modal disjunction uses the two contributions of (92) and the gate of
  (96). A possibility test affirms on nonempty positive output. Denial
  needs coverage by negative descendants and absence of a positive hit.
  A covered, positively supported input could never occur at the same
  parent for a certified scope. On nonempty inputs the extra test is
  redundant whenever each positive output extends some input.
* For worldly atoms A and B the positive test for ◇(A ∨ B) returns the
  input exactly under the two separate possibility conditions on a
  nonempty state. The proof permits the same point to satisfy both.

[Anaphora.lean](Anaphora.lean) proves that a sequential continuation B(x)
retains precisely the assignments introducing a value satisfying R and B
at the same world. With a fresh x and inhabited domain the following
identity holds on **positive output sets**, including the empty input.

    ◇(¬∃x R(x) ∨ B(x))  =  ◇¬∃x R(x) ∧ ◇(∃x R(x) ∧ B(x))

The first arm needs an input world with no R. The second needs an R
witness satisfying B. Freshness makes B undefined on the first arm.
The proof constructs the right-hand updates, including sequencing.
This concerns the anaphoric reading of (97)–(99). It does not impose
the asymmetric reading on compatible arbitrary predicates.

[Dual.lean](Dual.lean) implements a second conjunction using the sign-dual
gate suggested by (132) and footnote 32, then the same positive priority.
It has the same positive sequencing and Egli law. Write □F as ¬◇¬F.
With this gated conjunction the positive test for ¬□(∃x R(x) ∧ ¬B(x))
also equals the displayed right side, using the gated connective throughout.
The reason is specific. A surviving nonreader at one world cannot be
suppressed by a positive reading at that world. The theorem does not
assume full De Morgan equivalence.

**Cost.** Suppose a positive continuation and the positive output of
¬f ∨ ¬g share an input ancestor. Any coherent conjunction with that
positive sequencing must then reject exact positive equality of
¬(f ∧ g) with ¬f ∨ ¬g. This follows directly by applying separation to
the two alleged descendants (`dual_limit`). For a concrete example take
one world with no R, and another with two R objects of which one satisfies
B. In the second world the failing B is positive for ∃x R(x) ∧ ¬B(x).
The successful B contributes to the disjunction and is removed from the
denial of the conjunction. The nonreader still suffices for the outer
possibility test. In the two-world grid the inner outputs differ in 16
of 256 tables, with zero discrepancies in the outer positive tests.
The model is a consistency witness. Its treatment of negation and of
ambiguous antecedents still needs linguistic evaluation.

## 3   Native plural completeness

[Native.lean](Native.lean) imports [Cells.lean](Cells.lean) and uses
[Linglib's actual register operations](../Linglib/Semantics/Dynamic/Plural.lean).
Take any nonempty set of input states, two distinct registers u and v,
an arbitrary student set A and a read relation P(d,a). Background registers
are unrestricted. These two coordinates are assigned anew.

First maximize introduction of u under the condition that each defined
student belongs to A. Then maximize introduction of v subject to the
condition that every defined pair is a read pair. Maximality compares
non-dummy rows, not their projections. A feasible output contains all
admissible extensions, including a dummy extension per parent. It
dominates every competitor. For every maximal two-step output K,

    value u K = A
    (a,d) ∈ dep u v K  iff  a ∈ A and P(d,a).

The second introduction preserves the first register. Feeding both
equalities to `Cells.complete` derives the cell-wise reporting criterion
directly. A dummy book alongside a real book never establishes nonreading.

The row-universal tests allow empty restrictors. The native unary and
binary `atom` conditions add existential import. The theorem `loaded_iff`
proves exact equivalence of their two-step update with the row-universal
update **and** existence of a read pair for a member of A. If no pair
exists the row-universal construction still has outputs and the loaded
one has none. This is a semantic choice, not a change to Linglib.

## 4   How large must a separating context be?

Use a binary tree of complementary static filters. Each leaf checks the
Phase VI anaphoric possibility template on its own group of rows.
The two leaf readings use (45) and row-local denial respectively.
For an internal branch with a worldly filter A and child tests F,G use

    ◇(A ∧ F) ∧ ◇(¬A ∧ G).

The theorem `split_iff` proves the positive branch reduction for the
certified operators. The unmodified positive clauses yield the same
branch reduction. Each success restores its full input, so both child
tests must succeed. Empty groups fail. Use worlds tagged by their path
to realize independent groups. A row is a world–assignment pair, and
different rows at a world may differ in student assignment.

[Nested.lean](Nested.lean) works on this reduced tree of contexts. Lists
represent sets by membership. Repetition only increases the counted budget.
The separating direction is forced since success of the original gate
implies success of the local gate at each leaf.

1. Keep one nonreader and one reported reading in each leaf. This costs
   at most 2L rows and preserves every local success.
2. Select a leaf where the printed test originally failed. Its selected
   nonreader had a reader at the same world, otherwise the printed gate
   would have passed. Retain that reader as well. Every world retained at
   that leaf now has a reader. The printed gate still fails.
3. For sharpness give every leaf two worlds. In the first put a nonreader
   and a reader who failed to report. In the second put only a reader who
   reported. Every locally successful leaf needs the nonreader and the
   reporting row. At least one leaf also needs the third row to block
   the original test. Removing that row everywhere restores agreement.

For balanced trees of n splits along a path the exact worst-case minimum
is **2 × 2ⁿ + 1**. The first four sizes are 3, 5, 9 and 17. This is
exponential in split depth and linear in the number of leaves of the
expanded formula. The family disproves a depth-independent bound even
inside this restricted language. No general upper bound for arbitrary
nested formulas, or exponential blowup in expanded syntax size, follows.

The formal tree bound uses the Phase VI reduced leaf predicates. The
translation from whole formulas to tagged trees is argued above, with
finite checks on the independent assignment interpreter. It is not a
machine-checked compiler theorem. The bound concerns positive discrepancies
on subcontexts of the specified models, not the smallest countermodel
under arbitrary reinterpretation of predicates.

## 5   Reproduction

Run `bash Research/check_vii.sh` from the repository root with Lean 4.37.1,
the pinned dependencies and Mathlib cache, Bash 4+, and Python 3.10+.
The supplement remains outside the default build. The two exports cover
11 standalone and 28 native results. Lean and Nanoda check the same export
within each group. The script compares printed axiom reports and exported
root names and rejects axioms beyond propext, Classical.choice and Quot.sound.
Nanoda's axiom pretty printer emitted one diagnostic per export.

[The executable check](phase_vii.py) enumerates 16 observation relations,
256 pairs of unary predicate tables, and all 8, 64 and 4,096 subcontexts
at depths 0, 1 and 2. There were respectively 1, 3 and 15 separating
subcontexts with minima 3, 5 and 9. On the predicate grid the modal
conjunction probe changed in 40 cases and the positive anaphoric gate
passed in 56. The [interpreter](bilateral.py) retains its default behavior.
The optional separation mode enforces the new rule at each node.
These are mathematical controls, not frequencies of speaker judgments.

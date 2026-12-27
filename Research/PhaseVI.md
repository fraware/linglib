# When does epistemic possibility admit both signs?

Research note for the fork. For an independent derivation, use the
[review worksheet](Review.md) first. Equation numbers refer to
[Elliott & Sudo (2025)](https://doi.org/10.3765/sp.18.2).
The question concerns an additional coherence condition one might impose on
their first-order semantics. It is not attributed to the authors.

## Three different conditions

1. No output assignment occurs at both signs.
2. No input point has descendants of both signs.
3. No epistemic possibility test returns the same nonempty state at both signs.

Different assignments at a single world already figure in
[footnote 21, p. 24](https://semprag.org/index.php/sp/article/download/sp.18.2/sp.18.2/13607#page=24).
The authors explicitly tolerate that case for disjunction. This rules out
claiming the discovery of mixed witnesses. The issue investigated here is
what happens after an operator discards the witness coordinates.

For fixed support predicates P and N on parent rows and a subcontext S,
(73) affirms might if some row has positive support and denies might if
every row has negative support. On a nonempty S both tests return S
exactly when both criteria hold. Across **all** subcontexts, disjoint signs
of might are equivalent to pointwise separation of P and N. Use a singleton
for necessity, then the positively supported row for sufficiency.
This equivalence (`hereditary`) assumes support is stable under restriction.
A context-sensitive operator inside might need not satisfy that assumption.

## One world, two values

Fix an empty assignment, a fresh x, two R objects a and b, and B true
only of a. Put F = (∃x R(x)) ∧ B(x) and G = ∃x (R(x) ∧ B(x)).
Under (58), (61) and (73) the following are the actual output states,
with the common world omitted. The symbol e denotes the empty assignment.

| Formula | Positive | Negative | Failure |
|---|---|---|---|
| F | {x ↦ a} | {x ↦ b} | ∅ |
| G | {x ↦ a} | ∅ | ∅ |
| ◇F | {e} | {e} | ∅ |
| ◇G | {e} | ∅ | ∅ |

The last two rows agree positively as expected from (59). The first two
distinguish the scopes negatively as anticipated by (62). In F the
positive-positive and positive-negative cells alone force the last
operator to return e at both signs. The world and the input values are
preserved along each extension. Both definitions of descent considered
here give this result. Any change confined to existential denial leaves
these two cells intact if positive introduction is unchanged. The Phase V
guard discards a proposed denial with a positive descendant at that
existential. It has no jurisdiction over the later B test.

This impossibility result is minimal in the number of input rows and object
values for a total introduction followed by one bivalent test. With no
input there is no nonempty clash. The same object cannot satisfy B and
its complement. Two distinct values suffice. See `forced`, `sharp` and
`two`. No global lower bound on syntax size is proposed.

### Negative modal conjunction

Using the sign-dual of (92) for (132), the one-row example loses its
negative conjunction output. Add a second world with no R object.
The second world supplies a negative contribution from the first conjunct
and the original world supplies a negative contribution from the second.
At the former, B has no defined argument. The negative-unknown cell
retains that row. The negative state now covers both worlds. The positive
state retains a. Hence both signs of ◇F return the entire input.

For this reading, one input assignment per world and strict B, conflict
is equivalent to a good pair somewhere, a nonreader somewhere, and every
row either having no reading or having a bad pair. The good row must itself
contain a bad pair and differ from the nonreader. This proves sharp lower
bounds of two rows and two values (`gate_iff`, `gate_lower`, `gate_two`).
The sign-dual decomposition is a modeling decision, motivated by footnote 32.

One alternative changes the modal itself. Retain the positive test. Deny
only if negative support covers the input and positive support is absent.
This is forced by consistency, rejecting no originally unopposed denial and
introducing no new denial (`modal_guard`). It departs from (73). It neither
proves global coherence of other operators nor settles which rule speakers use.

## Compositional plural construction

[Plural.lean](../Linglib/Semantics/Dynamic/Plural.lean) defines cumulative
introduction and maximization by inclusion of non-dummy rows. We specialize
these operations to fresh product coordinates with one source seed per world.
A row consists of a parent i and either a defined value x or a dummy.
Require every input to have a successor, every output to have an input
and each defined successor to satisfy R. Maximize the defined subrelation.

The matrix containing all admissible defined successors and one dummy per
parent is feasible. It dominates every admissible matrix. Maximality thus
forces **every** admissible pair in every maximal output. Dummies outside
empty cells are optional. First apply the operation to the student restrictor
on a singleton. Project defined students. Apply it again to reading.
For any result J and arbitrary student predicate A,

* y occurs iff A(y).
* (y, some x) occurs iff A(y) and R(y,x).
* The absence of a defined book in an occupied cell, existence of a
  reported pair and coverage of all pairs reduce to their first-order tests.

Theorems `realizes`, `defined`, `total`, `complete` and `observation`
derive these facts even for empty restrictors. The first two discharge
the content of the assumptions in [Cells.complete](Cells.lean) for this
product representation. The Lean developments are separate. A general
representation theorem for arbitrary Linglib register structures and
a derivation of the linguistic choice of maximization remain open.

## Exact preservation for an anaphoric free-choice family

Consider ◇(¬∃x R(i,x) ∨ B(i,x)) with (96), arbitrary input rows i,
world map w, an inhabited common object type, fresh x, fixed row-local
bivalent R and B, and B undefined when x is absent. Assume inputs at one
world are mutually incomparable under value-preserving extension. The
alternative denial evaluates each singleton and vetoes a positive
value-preserving descendant. The veto leaves these atomic decisions intact.

For a subcontext S define H by the existence of an R-and-B pair in S.
The right arm tests H in either implementation. The left arm keeps rows
with no R anywhere at their world under (45), or with no R in that row
under local denial. B fails for lack of x on this arm, counted by (92a).
The negative output of the inner disjunction consists of the same R-and-not-B
pairs in either implementation. Thus the original and modified modal triples
agree precisely when the positive tests agree, for a fixed choice of descent.
This claim is about the outer test. The internal assignment sets need not agree.

**Maximal class.** For a fixed R and B, agreement on every subcontext is
equivalent to either no reported reading anywhere or no world containing
both a reader and a nonreader. Quantifying over all B eliminates the first
exception. This is a necessary and sufficient semantic criterion for this
template. It says nothing about a largest syntactic fragment with arbitrary
embedded modalities.

For necessity take a nonreader i, a reader j at its world and any successful
row k. In the subcontext consisting of these rows, every represented world
has a reader. Only the local gate succeeds. For sufficiency, uniform reader
status within each world makes the two left tests coincide. In the absence
of a reported pair both gates always fail. See `maximal` and `uniform`.
Three rows suffice and are sometimes essential. Choose j with no report
and k at a different world with a report. Deleting any one of the three
eliminates the distinction (`small`, `tight`).

**Descent matters.** Under value preservation no nonreader has a negative
descendant of the modal disjunction, ruling out a clash (`safe`).
Under the domain-only comparison in Definition 3.4 on equal input domains,
a bad pair anywhere at the same world suffices. Local denial then admits
a clash at one world with a nonreader and a reader with both a good and a
bad pair (`domain_example`). The original gate excludes it (`printed_safe`).
The existential veto remains value-preserving in both tests.

## Reproduction and limits

Run `bash Research/check_fibers.sh` from the repository root with Lean 4.37.1
including leanexport, leanchecker and nanoda_bin, Bash 4+ and Python 3.10+.
The standalone file imports Std. The script audits 21 theorem roots, checks
the exported root names and axioms, runs two kernels on one export and
executes [the finite replay](fiber_replay.py) and [list generation](experiments.py).
The reduced definitions and proofs are in [Fibers.lean](Fibers.lean).
The correspondence to the paper and the assignment interpreter is mathematical
and tested on finite inputs. No certified translation of the paper is claimed.

| Comparison | Result |
|---|---|
| One world, two values, all 16 R,B tables | 2 clashes under (61), 0 under (132) |
| Two worlds, two values, all 256 tables | 40 under (61), 16 under (132) |
| Four input rows, four possible statuses per row, 16 subcontexts | 520 disagreements out of 4,096 comparisons |
| 256 status profiles | 144 unstable, including 32 needing three rows |
| Domain-only descent, guarded rule | 232 clashes out of 4,096 comparisons |
| Two students and two objects, all restrictors and reading tables | 226 maximal paths, 114 with an optional dummy for a reader |

The four statuses are no reading, good only, bad only and both. The replay
uses canonical representatives, not equal weighting of all relation tables.
The two kernel checks share the exporter. Nanoda reported one axiom
pretty-printing diagnostic and zero type errors. The Lean audit and direct
export check both succeeded. See [the pilot protocol](Pilot.md) for what
speaker data would add. No empirical validation or first-in-literature
claim follows from these calculations.

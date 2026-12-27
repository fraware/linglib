# Exclusive disagreement on jointly assertable inputs

Phase XI · [Structure and computation](StructureXI.md) · [Verification](AuditXI.md)

## 1   Observation and result

[Elliott & Sudo (2025), pp. 18–19, (53)–(54)](https://doi.org/10.3765/sp.18.2)
evaluate assertability by asking whether any input possibility lacks a
descendant in both output signs. Under that criterion denial is compatible
with assertability. For maximum discrimination impose all four requirements
on a nonempty subteam T of a fixed ambient team S.

* Every input has an original positive descendant.
* The original negative output is empty.
* The revised positive output is empty.
* Every input has a revised negative descendant.

This excludes gaps, overlap and partial success. Denote the minimum
cardinality by μ± and assign infinity if there is no witness. As in
[Phase X](PhaseX.md), the original comparison uses pooled world denial
for existentials, ordinary strong Kleene conjunction and unguarded
possibility. The revision is Joint with atom pruning, guarded possibility
and singleton-fiber denial. The two sides use the same fixed model.
Both support this construction with value-preserving extension. Private
tag names also allow domain inclusion on the original side.

**Theorem.** A fixed formula with one fresh binder, no overwriting, two
worlds and modal depth one has μ± = 2n+1 for each positive multiple n of
three. The original signed sets on the witness are (T[z], ∅), where T[z]
is the full random extension, and the revised sets are (∅, T).
In particular even ordinary directional disagreement requires the full
team. The result concerns assertability of the complete sentence at T.
Some embedded updates have undefined inputs.

### Construction

In world 0 take vertices V_i and links L_i with cyclic indices modulo n.
Link i carries tag i. Vertex i carries tags i−1 and i, value 0 in role
i mod 3 and value 1 in role (i−1) mod 3. Other coordinates are undefined.
Either use private tag names with value 1, or write each index into its
residue-class tag register under value descent. Add exactly one row in
world 1, with all roles undefined. Call it the anchor. For the finite
test the fresh date variable z ranges over two values. Open(z) is true
on both dates in world 0 and false on both in world 1. The proof works
for any nonempty common entity domain with Open constant by world.
The two-value test uses a binder-specific range, since tag values need
not be dates. Equivalently extend Open to all values in a one-sorted
domain and use that domain for the binder.

Let P_k be the strict test that role k has value 1. Use

    B = ¬((□P₀ ∧ □P₁) ∧ □P₂)
    M(z) = ◇Open(z) ∧ ◇¬Open(z)
    F = ∃z (B ∧ M(z)).

Here □ is negated possibility of negation. The formula is fixed as n
varies. Choosing three roles prevents the preceding vertex from supplying
the same outgoing obstruction as the successor.

### Proof

On any selected input with both worlds, M is positive throughout and
has no negative output. On a one-world input it is negative throughout
and has no positive output. On any nonempty single-origin random fiber
the second case applies. This last property uses constancy across dates.

On the pooled extension each date creates a copy of the selected graph.
Distinct dates do not share an input ancestor at that stage under value
extension. Domain-only comparison ignores dates, but the original
negative box only asks whether some atom was denied. The anchor supplies
neither atomic sign and belongs to a different world. As in
[Blocks](Blocks.lean), original B returns the state positively iff
there is a vertex. Revised B does so iff a selected vertex i lacks its
selected link L_i or its selected successor V_(i+1). The reason is that
the only potential selected ancestor shared with a positive row for
the false role of V_i is L_i. A negative conjunction of state tests
reports the union of their negative signs, including the case where
one operand is unknown.

Positive sequencing and the positive existential clause now imply that
original success requires the anchor and a vertex. Revised positive
failure then requires no defect. Cycling from that vertex forces every
vertex and link. Conversely all 2n+1 rows satisfy these conditions.

On the full input, every origin has a positive child in the original
pooled scope. Pooled denial retains no input from a world with such a
child. In the revised reading evaluate the body separately on each
origin's fresh fiber. M is negative throughout that fiber. The negative
conjunction is the whole fiber even if B is undefined, and the positive
conjunction is empty. Local existential denial thus selects the parent.
No pooled positive descendant exists to prune it. Consequently every
parent survives negatively. This establishes all four observations. ∎

[Assertable.lean](Assertable.lean) checks the state-test calculation
and the cyclic minimum at this reduced interface. The lifting of the
tag construction through the extra world and binder is the argument
above, checked on finite instances by [mutual_xi.py](mutual_xi.py).
The script checks every subteam for n=3,6 in both tag encodings. It
compares entire positive sets on every subteam and all three cells on
the full inputs. The previous binder-free result alone did not establish
mutual assertability. The new construction spends one fresh occurrence.
Whether zero binders suffice for this stronger comparison remains open.

## 2   A linguistic diagnostic using ordinary predicates

Consider a library deciding whether to send a reader to a branch on
one of two dates. The catalogue contains two candidate books. One is
on loan, the other is on the shelf. One record has an unresolved book
reference. Reports about a closure disagree. One schedule has the
branch open on both dates, the other has it closed on both.

> There’s a day when the book might be on the shelf and the branch
> might be open or might be closed.

The intended logical reading is a conjunction of two separate possibilities
about opening, plus the possibility that the book is not on loan. To avoid
an inclusive-disjunction reading, the primary experimental wording is

> There’s a day when the book might be on the shelf, and for that same
> day it’s possible the branch will open and possible it will stay closed.

Treat on-shelf and on-loan as exhaustive alternatives in this vignette.
The form tested is ∃z (◇¬Loan(x) ∧ M(z)). In the open world include
x bound to each candidate and one unresolved row. In the closed world
use one unresolved row. No graph predicate, arbitrary successor table
or reset occurs. The open-world unresolved row is a common ancestor of
the opposite book values. It suppresses the negative Loan row in Joint.
Thus the same outer-binder argument predicts exclusive original acceptance
and exclusive revised denial. Deleting that one unresolved row restores
agreement on positive output. A symmetric closure schedule gives the
same result. Constant schedules eliminate positive success.

The script tests all 16 binary date tables and the deletion control.
The signed reversal is checked for the two schedules constant within
world and opposite across worlds. If opening varies across dates in
one world, M may succeed inside a singleton-origin fiber. The predicted
denial then needs a new calculation.

**Interpretive limits.** The book reference is stipulated to remain
partially resolved in a world containing both resolved alternatives.
This is a substantive representation hypothesis. A listener might
resolve the definite description uniquely, accommodate a new referent,
reject the premise, interpret possibility relative to changing information
sources or distribute the date quantifier differently. The earlier fresh
history theorem rules out this particular overlap for its fragment.
The vignette tests whether the representation is defensible. It is not
evidence that speakers adopt it.

A useful contrast crosses residual unresolved records with uniform
versus date-varying schedules. Keep both candidate books and closure
reports constant within each matched pair. Ask separately whether the
utterance fits the information, whether its denial fits, and whether
the reference is interpretable. Elicit the selected day and book in a
continuation. Collect a paraphrase before assigning a logical reading.
A rise in reference failure alone would not support the denial prediction.
The linguistic materials are proposals. No participant data were collected.

# Choosing a separating team for one fixed formula

Companion to [the manuscript](PhaseX.md). The decision problem asks
whether some subset of the input has nonempty original positive update
and empty revised positive update. The domain, predicates and worlds
stay fixed. Use finite extensional tables, explicit initial rows, value
descent on both sides, the two readings of [bilateral.py](bilateral.py)
and ordinary conjunction. Complexity results here are written proofs
with machine-checked lemmas. They do not formalize computational complexity
classes or reductions between Turing machines in Lean.

## 1   Fixed-formula data complexity

**Theorem.** For a single fixed formula, existence of a separating
subteam is NP-complete. This holds with one world, x the only initially
assigned name and no cardinality budget.

Membership follows by guessing a subset and computing both readings.
Fixed syntax bounds the number of calls, the number of written names
and the depth of singleton-fiber invocations. Each input row has at most
a fixed power of the domain size many generated variants. Set operations,
comparisons and scans thus take polynomial time in the explicit data.

### A relational filter

Define the fixed formula

    M_R = ¬∃z (x=z ∧ ∃x R(z,x)).

Let S consist of rows assigning only x. Write i for x=i.
Under the revised interpretation its positive output equals

    {i ∈ S | no R(i,k) for any k, and no R(j,i) for j ∈ S}.

The fresh equality copies j to z. Positive children have z=j and x=k
for R(j,k). A singleton with no outgoing edge has a denied body on its
matching z, and any outgoing edge defeats local denial. The outer
negative is then removed if an output extends its original input.
Exactly the selected incoming edges do this. [Miss.filter](Miss.lean)
proves the set equality on native assignments with Nat values, including
the inner negative cell. Finite extensional relations embed into Nat by
making them false outside the domain. The derivation uses only matching
copies for positive outputs and an inhabited domain for the negative
witness. A nonmatching z supplies no positive row, so extending the
domain introduces no new relevant hit. M_R returns original rows and
can feed another M_R.

### Reduction from satisfiability

Use monotone clauses, each entirely positive or entirely negative,
allowing a mixture of clause types within an instance. A direct reduction
from [SAT](https://courses.csail.mit.edu/6.5440/fall23/lectures/L04.pdf)
replaces each variable and its negation by two positive names p and q,
adds p ∨ q and ¬p ∨ ¬q for each pair, and replaces every original literal
by the corresponding positive name. Exactly one name per pair holds.
Duplicate clauses if necessary to obtain at least two indexed clauses.

For m indexed clauses the available values of x are two rows A_i and B_i
per clause and one row per occurring signed literal. A distinguished dummy
value belongs to the domain and has no input row. Relations below always
run from producer to target. To restrict M_R to a target sort, add an
edge to the dummy from every input node outside that sort. These extra
edges never supply an incoming edge to a selected target.

Use four defect tests.

1. Target A rows with edges B_i → A_i. Some A lacks its B iff ◇M_AB.
2. Target B rows with edges A_(i+1 mod m) → B_i. Some B lacks the next
   A iff ◇M_BA.
3. Target A rows of positive clauses. From each positive literal draw
   edges to all such clauses containing it. Test ◇M_pos.
4. First use a relation X sending every positive literal to its negative
   mate, or to the dummy when the mate has no row. X has no other edges.
   M_X removes all positive literals, removes a negative literal when
   its mate is selected and keeps all clause rows. Now target A rows of
   negative clauses with edges from the appropriate negative literals.
   Test ◇(M_X ∧ M_neg).

Each test is a state test. Let Bad be their binary disjunction using
D(f,g) = ¬(¬f ∧ ¬g). Joint satisfies ordinary positive union on state
tests by the negative conjunction law [BoxTests.seqNegative](BoxTests.lean).
No modal disjunction gate is used here.

A final gate makes the comparison directional. Put

    Q = IsA(x) ∧ ∃x ⊤
    Gate = □Q ∧ ◇¬Q
    F = ◇IsAZero(x) ∧ D(Gate,Bad).

Here IsAZero denotes the singleton A_0. The number of symbols, names
and predicate arities is constant. The clause graph is part of the model.

Joint Gate has empty positive output. A successful box would entail
that Q has no negative output on the unchanged input. Then ◇¬Q fails.
Both gate operands are state tests. Thus on a team containing A_0 the
revised F succeeds iff some defect occurs. If it fails there, the first
two tests force every clause pair around the cycle. Declaring a variable
true when its positive literal is selected satisfies all positive clauses.
Each negative clause has a selected negative literal whose positive mate
is absent, so it too is satisfied. Teams missing A_0 cannot separate
because both prefixes fail.

Conversely choose every clause pair and all occurring literals true
under a satisfying assignment. Every revised defect is absent. Original
Gate succeeds since A_0 produces all x values and B_0 contributes to
the negative cell. The false left cell of ¬Gate ∧ ¬Bad passes the team
to the right, where the three cells jointly contribute at least one row.
Hence original F succeeds. This closes both directions in polynomial
size. [Selection.reduction](Selection.lean) checks the selected-token
condition and clock argument. The finite table compiler and the assembly
of all connectives into F are checked by execution and the argument above.

This theorem settles the worst case over fixed formulas. It assigns
no such complexity to the binder-free example B or to the two-register
girth formula. The decisive extra operation is suppression by a *selected*
producer. Positive inclusion constraints alone are closed under union.

### Tests and possible confounds

[sat_x.py](sat_x.py) checks every subteam in five small structures,
including an empty clause, a contradictory pair and two mixed-sign
clause families. It compares the directional gap for each team to the
token condition and the existential answer to direct satisfiability.
The five structures give 340 comparisons. [audit_x.py](audit_x.py)
independently enumerates all 63 nonempty families of nonempty monotone
clauses over two variables. This second check isolates the combinatorial
reduction. It does not evaluate dynamic semantics. The script's one-clause
examples work by a self-return through the B copy. The Lean clock lemma
uses m ≥ 2. Clause duplication reconciles these cases for the reduction.

## 2   Bounded positive dependencies

[Selection.budget](Selection.lean) formalizes the numerical part of the
vertex-cover reduction. An edge row requires the next edge and some
selected endpoint. Requiring edge 0 forces all m edge rows, giving
cost m plus the number of chosen endpoints. The two sorts are disjoint.
See [Phase IX](ComplexityIX.md) for the explicit support-table encoding.
This NP-completeness result needs a size budget. Section 1 does not.

## 3   Combined complexity

Allow the formula tree to vary. The combined finite problem is
PSPACE-complete. We record details because the representation of the
Boolean matrix and whether the gate is truth-functional matter.

For hardness use a closed prenex quantified Boolean formula φ over
two values, with fresh distinct names disjoint from the gate coordinates.
Use unary truth tests, negation and conjunction for its matrix.
Eliminate universal binders by duality. [Matrix.lean](Matrix.lean)
proves that after the variables have values, literal tests have exact
complementary outputs on separated teams. Sign exchange and ordinary
conjunction preserve that property. Matrix.certify converts it into
a statement about positive and negative descendants. No exponentially
large truth table for the matrix is used by this construction.

[Prefix.lean](Prefix.lean) proves that a fresh Boolean assignment preserves
uniqueness of origins. For every subteam each positive existential
descendant comes from a true child. A denied existential retains an
origin exactly when all its children fail. Since distinct origins share
no extension, pruning never removes such a denial. Prefix.sound lifts
this through arbitrary binding and sign exchange, with a matrix
correctness hypothesis and novelty at each input. Matrix correctness is
supplied inductively as above. The freshness and closedness side
conditions follow from the prenex renaming convention.

Use the four-row ring with the formula H of [Phase VIII](PhaseVIII.md),
interpreting its two values as Booleans. Consider ¬(¬H ∧ φ).
On the whole ring original H succeeds as the identity. Matrix.original
shows that this guarantees original success independently of the
original reading of φ. Joint H never succeeds and its negative is a
state test. On every nonempty subteam the game evaluates to the same
truth value at every origin. Matrix.finalGate proves revised success
iff that truth value is false. No empty input separates. Hence existence
of a separating team is equivalent to truth of φ even with budget four.
The transfer of the four-row example to Bool, syntactic renaming and
the polynomial encoding argument remain written steps. See
[TQBF completeness](https://ocw.mit.edu/courses/18-404j-theory-of-computation-fall-2020/resources/lecture-18-pspace-completeness/).

For the upper bound enumerate input subsets with a bit vector. Evaluate
membership of a queried row in an intermediate output by depth-first
scans of possible assignments. Each scan counter stores one world and
one value or undefined marker per coordinate. A delayed input to a right
child asks for membership in a left sign. That request moves to an
earlier stage. A singleton fiber stores its generating row. Under the
syntax-tree encoding each stack path visits each connective in a bounded
number of stages before entering its children or requesting its input.
Branches of a scan reuse space. This uses polynomial space even though
the intermediate team can be exponentially large. The proof assumes
explicit finite models and ordinary finite predicates. It excludes
arbitrary executable or oracle-valued interpretations.

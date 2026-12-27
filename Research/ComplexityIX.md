# Which decision problem is being solved?

[Phase IX](PhaseIX.md) compares nonempty original positive output with empty
revised positive output. This note distinguishes three input encodings.
Complexity classifications below are paper arguments. Only the translation
and fixed-point correctness stated in [Dependencies.lean](Dependencies.lean)
are machine checked.

## 1   Fixed positive support tables

Take a finite set S of possible input rows. A box k has a kernel R_k(j,o)
when its positive scope on T is exactly the union, over j in T, of outputs
o related to j. D(i,o) tests descent. This additivity hypothesis concerns
the entire positive scope. It holds for sequences of pointwise tests and
random assignments, by relational composition. For an obligation k make
the explicit table

    E_k(i,j) iff some o satisfies D(i,o) and R_k(j,o).

Thus each selected i needs a selected producer j in each table. Add
positive hits T ∩ A_h nonempty. An unguarded box is the identity when
coverage holds and returns empty otherwise. A sequence of such boxes and
existential hits succeeds on a nonempty T exactly under these conditions.
Dependencies.translate checks the quantifier interchange. In relational
notation this is T ⊆ π₁(E_k ⋈₂ T) for every k. These are inclusion
constraints on derived relations with fixed background tables, not
necessarily syntactic inclusion atoms on the original assignment columns.

Conversely arbitrary finite tables have a representation. Use rows x=i,
fresh z, and the scope ∃z(x=z ∧ ∃x R_k(z,x)) with R_k(j,i) iff E_k(i,j).
Coverage with value descent tests exactly the stated producer condition.
A hit is a possibility over a unary predicate. The direction of each
edge is from a requirement to a producer. The algorithm and complexity
bounds use explicit tables, not succinct predicates.

To turn these acceptance examples into directional separation examples,
include two extra isolated self-supporting rows, require both by unary
hits, and at the end sequence the test □Q ∧ ◇¬Q for Q = A(x) ∧ ∃x ⊤.
Let A distinguish the two extras. The original box passes since resetting
x from the A row covers every input. The false-true cell from the other
row supplies the negative hit. In Joint the first box forces empty Q
negative support and the last test then fails. Only two forced rows
are added to any optimum. Give original hit predicates no extra members.

### Existence

Iterate deletion of every row missing support in some table. A supported
subset survives every round by induction. At most |S| strict rounds are
possible. The fixed point contains every supported subset, and a feasible
nonempty team exists iff this fixed point is nonempty and hits every
required set. Dependencies.greatest and decision prove both claims.
A queue with reverse adjacency and live counts per (row,table) processes
each edge at most once after initialization.

For two tables and one required root, existence is **P-complete** under
logspace reductions. Reduce the fan-in-two monotone circuit value problem.
Use one row per gate. A true input supports itself in both tables and a
false input has no support. An AND gate needs its left child in table
one and its right child in table two. An OR gate has both choices in
both tables. Require the output gate. Induction in topological order
proves every supported node true. All true nodes together are supported.
This is computable by streaming the circuit. See [Goldschlager's theorem](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Problems/MonotoneCircuitValue/Completeness.html).

With one table and a specified root the question reduces to reaching a
cycle. Guess a path and a nonempty cycle of length at most |S| each in
logarithmic space. Conversely layer a directed reachability instance by
time 0 through |S|, allow waiting, and add the only cycle as a self-loop
at the target in the last layer. The start in layer zero is viable iff
the target is reachable. This yields NL-completeness. Compare
[Hannula & Hella, Lemma 14 and surrounding results](https://arxiv.org/pdf/1903.10706).
The graph argument and the one/two obligation contrast have strong precedent.

### A cardinality budget

With two tables, one required root and an input budget the problem is
**NP-complete**. Guess the selected set and verify membership and supports.
For hardness take a nonempty simple graph with m edges and target vertex
cover size k. Make one row per edge and per vertex. Force the first edge
row. Give each edge row its cyclic successor as sole table-one producer
and its two endpoints as table-two producers. Vertices support themselves
in both tables. Every solution includes all m edges. Its selected vertices
form a cover. Conversely any cover completes a solution of size m plus
the cover size. Use budget m+k. See [Vertex Cover](https://www.cs.swarthmore.edu/~fontes/cs46/20s/misc/Sipser-ch7.pdf).
[dependencies_ix.py](dependencies_ix.py) tests all 63 nonempty graphs on
four labelled vertices and the two-table translation on two rows.

The twice-girth result for H is polynomial because its particular two
tables force paired diagonal and off-diagonal rows. General table hardness
does not transfer to that restricted form.

## 2   Why a universal positive translation fails

Supported teams satisfying positive hits are closed under nonempty unions.
So are existential projections of such constraints if projection commutes
with union. Unrestricted formula success fails this test. Write □ for
dual possibility and use ordinary disjunction defined by sign reversal
of conjunction of reversals. The formula □P or □¬P succeeds on either of
two singleton states disagreeing on a total atom P. Their union fails
both boxes. This rules out a uniform translation preserving each team's
success by fixed positive support tables and hits alone.

Even directional separation fails union closure. Take two copies of
the four-row H ring in distinct worlds distinguished by P, each copy
homogeneous in P. Sequence the preceding homogeneity test before H.
Each copy separates, and the union fails the first test. The negative
result concerns team-preserving translations. It does not exclude
reductions of a decision problem to a richer representation.

## 3   Combined complexity with finite domains

Allow the formula tree to vary. Use explicit finite worlds, finite
nonempty entity domains, extensional predicate tables, an explicit initial
team, and polynomially named coordinates. Use the clauses of bilateral.py
for atoms, sign exchange, conjunction, possibility and existential updates.
Use value descent on both sides, pooled world denial on the original
side and local denial plus separation on the revised side. Seek a subset
with original success and revised failure. With or without a budget, this
decision problem is **PSPACE-complete**.

**Space upper bound.** Enumerate candidate subsets with a bit vector.
Represent an intermediate state by a membership procedure, not a stored
team. One possibility takes polynomial space. Enumerate possibilities
by a mixed-radix counter including undefined values. Test existence,
lower closure, coverage and pruning by sequential scans. For a conjunction
evaluate each second-operand sign with a delayed input referring to the
first operand's chosen sign. Unknown reads the two computed sign definitions
and the incoming state. A singleton fiber is represented by its generating
row. For each syntax occurrence the membership definitions have a fixed
acyclic order from input to raw signs to pruned signs to failure. A request
to an input goes to an earlier stage, including when a right child reads a
left child. For local denial the scope is invoked on a new fiber instead
of the pooled input. The generator is a stored row. No such call recurses
into its own output. Equivalently, on any stack path a binary node visits
at most a right subtree then a left subtree, and a unary node descends
to at most one body before demanding its incoming state. Repeated scans
and separate branches reuse stack space. The depth is polynomial in the
formula tree, with polynomial data per frame. Running time need not be
polynomial.

**Hardness.** Use a closed prenex quantified Boolean formula φ over
{0,1}, assigning distinct fresh variables, strict unary truth tests and
a Boolean matrix written with conjunction and negation. Express universal
quantifiers by duality. In Joint, on inputs uniform on the already bound
coordinates in the sense of common domain, the positive and negative
updates support exactly the true and false origins respectively. For
the matrix this follows from total pointwise Boolean evaluation. For
an existential, the pooled positive output has a descendant exactly
when some child succeeds. The singleton-fiber negative test selects
precisely parents all of whose children fail. Distinct parents disagree
on an immutable coordinate or world. Pruning loses no needed denial.
Sign reversal exchanges the two support sets. This proves the induction
for a fresh prenex prefix and its duals. In particular a closed true
formula has positive descendants for every input and empty negative
output, and the converse holds for a false formula.

Use the four-row H input on separate coordinates x,y and the formula
¬(¬H ∧ φ). On the full ring original H succeeds as an identity test.
The false left cell of ¬H feeds φ on the whole state and the union of
its three signs is nonempty, regardless of the original reading of φ.
Hence the original compound succeeds. Joint H has empty positive output
on every subteam and its negative is either the whole input or empty,
by the state-test laws. Thus ¬H has no negative output. On any nonempty
subteam φ runs on the whole input in either the true or unknown left
cell. When φ is true its negative is empty, hence the revised compound
fails. When φ is false its negative is nonempty and its positive is empty,
so pruning preserves that negative contribution and the revised compound
succeeds. The empty team never separates. Existence of a separating team
is equivalent to truth of φ, with constant budget four. See
[MIT, TQBF completeness](https://ocw.mit.edu/courses/18-404j-theory-of-computation-fall-2020/resources/lecture-18-pspace-completeness/).
[qbf_ix.py](qbf_ix.py) checks all binary truth tables and two-quantifier
prefixes on every subteam of the four-row input.

The completeness arguments are written reductions. They do not claim
priority for the underlying complexity phenomena or a complexity result
for arbitrary higher-order Lean functions. For fixed unrestricted formulas
and explicit finite data the subset problem has the immediate NP upper
bound by guessing the subset and evaluating a fixed number of updates.
The classification above concerns the explicit positive fragment and
the variable-formula problem.

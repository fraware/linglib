# How many assignments witness a disagreement in bilateral update semantics?

Research manuscript for independent review · Phase X · 27 December 2026

## Abstract

One way to keep verification and falsification apart in a dynamic system
deletes a negative output whenever the two signs extend a common input.
How much of a context must one keep to observe the effect? We show that
a fixed sentence with three unary tests and no binders needs arbitrarily
large subcontexts. A family of alternating partial assignments realizes
the obstruction. A single destructive write after a sequence of fresh
introductions suffices to generate it from an empty assignment. On the
full example the revised test is undefined. Two complementary bounds
explain the role of structure. A labelled cycle problem computes exact
minima for a restricted incidence class. Bounded tree-depth of the
comparability graph yields a uniform bound for all binder-free tests over
fixed atomic labels. For uniform fresh inputs a separate finite-support
argument applies. Finally, directional separation is NP-complete for
one fixed formula with rebinding. These are formal comparisons of two
specified interpretations. The paper includes no speaker judgments.

[Proof status and replay](AuditX.md) · [Decision problems and reductions](ComplexityX.md)

## 1   The observation

An input row is a world and a partial assignment. Write p ≤ q for equal
worlds and extension preserving every assigned value. Write p ≤d q for
equal worlds and inclusion of the sets of assigned names. Inputs are finite
sets. A signed update has positive and negative outputs P and N. Input
rows with no descendant in either form its unknown update. Negation
exchanges signs. Conjunction processes each of the three left cells with
the right operand and combines cells by strong Kleene conjunction.
Possibility returns its input positively if P is nonempty and negatively
when every input has a descendant in N. Necessity abbreviates ¬◇¬.
The original comparison uses unguarded possibility, pooled denial of
existentials by world and reassignment where explicitly indicated.
For the binder-free example the existential clause is irrelevant.

The revised interpretation, Joint, evaluates existential denial on a
singleton fiber, guards negative possibility by absence of positive
output and imposes the following priority rule at constructors, including
strict atomic tests. Given current input U, retain negative row b iff

    b ∈ N, b ∉ P, and there are no p ∈ U, a ∈ P with p ≤ a and p ≤ b.

Negation acts on already certified signs. This rule protects both output
disjointness and separation by input ancestor. It is an additional design
choice. The original source explicitly allows destructive update, formulates
descent by domains, and allows overlaps in the discussion of assertability
[Elliott & Sudo 2025, pp. 16, 18, 24–25](https://doi.org/10.3765/sp.18.2).
Sections 2–3 specify when the two orders agree.

Fix a model M, formula F and ambient input S. The quantity studied is

    μ(F,S) = min {|T| : T ⊆ S, P_original(F,T) ≠ ∅, P_Joint(F,T) = ∅}.

An empty family has minimum infinity. All bounds below concern finite
minima. The model stays fixed under deletion. Generated assignments,
formula length and minimum model size are different parameters.

## 2   A fixed binder-free sentence

Let P_k inspect role register k. It is true at 1, false at 0 and
undefined at a missing register. Fix

    B = ¬((□P₀ ∧ □P₁) ∧ □P₂).

For every positive multiple n of three, take n vertices V_i and n links
L_i in one world. Indices wrap modulo n. Link i carries tag i. Vertex i
carries tags i−1 and i, value 0 at role i mod 3 and value 1 at role
(i−1) mod 3. Other roles are undefined. All rows also have the same
seed value. There are two ways to store tags.

* Give tag i a private register set to 1. Domain comparison and value
  extension now coincide on the entire team. This is the Lean instance.
* Write i in one of three tag registers selected by i mod 3. Under value
  extension a link still extends to exactly its two endpoints. This uses
  six varying registers for every n. A common seed is optional for B.
  Domain inclusion loses tag identity in this implementation.

**Theorem 1.** With private registers, μ(B,S) = 2n under either descent
order on the original side. The same holds for the second encoding with
value descent.

**Proof.** Each box is a state test. Its negative sign reports nonempty
negative support of the enclosed atom. For state tests the negative sign
of conjunction is the union of the negative signs. To see the potentially
delicate case, if the left sign is negative the right test receives the
entire state and one or more of its three cells exhausts that state.
If the left negative sign is absent, its positive or unknown cell passes
the input to the right. Certified state tests retain this law since a
simultaneously successful positive sequence excludes both negative signs.

Consequently original B succeeds just when a vertex is selected.
At V_i only P_(i mod 3) is false. The only possible common selected
ancestor with a positive row for that role is L_i. The other incident
link joins V_i to V_(i−1), which lacks this role. The vertex itself
extends only to itself. Hence the negative survives exactly if L_i or
V_(i+1) is missing. Revised B succeeds exactly when some selected vertex
has this defect. A nonempty discrepancy needs a vertex and no defects.
Following successors forces all vertices and all links. Conversely the
entire team has no defects. All intermediates are subsets of the input,
so order agreement on its rows suffices. ∎

On the entire team each role has an opposite-valued vertex with no
positive descendant. Each box thus lacks positive support. The revised
negative signs of all three boxes have also disappeared. Revised B is
undefined everywhere. Original B succeeds everywhere with empty negative
output. A model comparison that admitted only sentences assertable in
both readings would exclude this example. This distinction is essential
to its linguistic interpretation.

[Incidence.lean](Incidence.lean) discharges both hypotheses of the
previous abstract layout and proves equality with the full team for any
separating subset. [Stock.lean](Stock.lean) checks a bijective enumeration
by Fin n × Bool, comparability, order transport and the domain-based
blocking equivalence. The native implementation has value order. The
private-tag domain conclusion follows by the subset argument above,
without constructing a second copy of the interpreter in Lean.

## 3   Which contexts are reachable?

A fresh antecedent history and a binder-free diagnostic have different
restrictions. The [fresh-history theorem](ElliottReach.lean) proves that
starting from a uniform input, successive fresh updates of the specified
atomic, binary and quantifier fragment preserve incompatibility of
distinct rows. An incident link and vertex are comparable, as checked
in Stock.comparable. Hence this family is unreachable in that fragment.
For value descent, fresh histories of that kind preclude the example
even though B itself contains no binder.

Here is a constructive converse for sufficiently rich finite models.
Assume a domain with at least as many values as output rows, individual
equality tests, and extensional unary and binary predicates chosen for
the intended table. Give the desired rows distinct temporary seed values.
Introduce a seed by existential assignment restricted to those values.
For every coordinate y that is sometimes defined, use

    Skip_y(seed) ∨ ∃y Graph_y(seed,y).

Skip is true just where y should be missing. Graph is the partial
function giving its required value. When a column is total use the
existential directly. The true left cell consists entirely of rows that
have no graph child. It retains them through the negative right cell.
Every row in the false left cell has a unique positive child. The
partition before evaluation matters under domain-only descent. Replacing
Skip with constant truth loses rows under pooled denial. Each nonconstant
column has both contributions required by the modal disjunction (96).

The seed now prevents the intended links. A bare reset to 1 loses
subsistence of all previously different seeds under value extension.
Instead assert the following two updates in order.

    ⊤ ∨ ∃seed (seed = 1)
    seed = 1

The first collects the reset outputs and retains through the unknown
right cell every old row that would otherwise lack a descendant. Its
negative sign is empty. The second test is total, with an ordinary
negative result on old unwanted seeds. All construction steps are
assertable. Under domain-only descent every seed already subsists in
its own reset output. The filter still produces precisely the requested
team, augmented by the common seed. One rebound occurrence suffices.
If the target already has an appropriate constant column it serves as
that seed. The argument assumes freely chosen predicates. It assigns
no fixed English lexical meanings to the table columns.

[reach_x.py](reach_x.py) executes both ordinary and gated alternatives,
both tag encodings and three semantic settings for n=3,6,9, including
the pre-reset control, the failing bare-reset control for value descent,
exact post-filter row equality and the final signs. The fixed-slot
construction has nine updates for every tested n. The private-register
construction has n+6. This is a written construction with finite tests.
Its general compilation from arbitrary tables is outside the Lean audit.

## 4   A structural criterion and its limits

Consider inputs split into active vertices and neutral links. Assume
each active row is negative for exactly one of the tested roles.
Each obstruction to a negative at i must consist of a selected neutral
link k and a selected positive vertex j for that role. Let E(i,j,k)
record all such triples. Assume the criterion is stable under deletion
of other rows. A separating choice is now precisely a nonempty selected
vertex set with at least one such supported step from every vertex.

**Theorem 2.** Its minimum equals the minimum, over simple directed
cycles with one licensing label chosen per edge, of

    number of vertices + number of distinct labels used.

Choose a successor and a label at every selected vertex. Restrict to a
minimal nonempty successor-closed subset. Every vertex of that subset
reaches every other, so its chosen function is a single cycle. Keep its
vertices and exactly the labels it uses. Conversely any such labelled
cycle is feasible. [Witness.optimum](Witness.lean) proves the budget
equivalence including shared labels. With directed girth g on the
projected graph, g ≤ μ ≤ 2g. Thus over any family satisfying the hypotheses,
bounded finite girth is equivalent to bounded finite witness size. With
private edge labels the upper bound is attained.

The order alone cannot determine the answer across arbitrary predicates.
On the very same orders assign all strict tests truth at every defined
value. Then no negative is available, so there is no directional gap.
The examples of Theorem 1 have height two and comparability degree two.
Neither of those bounds controls finite witness size.

### A broader sufficient condition

For a fixed finite set of atom labels and the binder-free fragment of
Section 1, bounded tree-depth of the undirected comparability graph
suffices. Use the same descent order on both sides, or label both
relations and take the union of their comparability graphs. This
argument permits arbitrary modal depth. Here are the details.

Represent the current state by a unary query U over the original rows.
Atomic signs intersect U with the respective labels. Unknown is U minus
the rows with an upward witness in either sign. Swapping signs is
immediate. Conjunction substitutes each left cell as the input query
for the right operand and unions exactly the relevant cells.
Possibility reads global existence and absence of uncovered rows.
For pruning use

    N ∧ ¬P ∧ ¬Down(U ∧ Up(P)).

Up and Down include equality. Global nonemptiness also expresses both
disjunct gates. These clauses translate every signed membership query
into Boolean operations and three existential directions. A surjective
map preserving labels and edges and lifting each upward and downward
edge preserves every such query in both directions. [Quotient.lean](Quotient.lean)
checks this modal induction and the pruning identity for one order.

Take a rooted forest of height h whose ancestor closure contains every
comparability edge. Encode at each node its atomic labels, depth, and
directions of all relations to each ancestor depth. With c atomic
Boolean labels and r orders there are at most L = (h+1)·2^(c+2rh)
node labels. Work upward. Keep a single representative of each isomorphism
type of reduced child subtree, including at a virtual root. Folding a
deleted copy onto its representative is surjective, preserves labels
and lifts both directions. Edges inside a copy lift by isomorphism.
External neighbors are all ancestors with identical recorded incidence.
A retained external node lifts through its retained neighbors. There
are no edges across sibling subtrees.

For an explicit bound set T₀ = S₀ = 0 and use
T_(d+1) = L·2^T_d and S_(d+1) = 1 + T_d·S_d. The reduced forest
has at most T_h·S_h rows. It is an induced subteam and preserves
success of both readings. Apply the construction to an already
separating team. This is a sufficient condition and a paper proof.
Bounded tree-depth is stronger than bounded order height. The folding
method has precedents in modal logic and bounded-height tree kernels
[listed below](#7--prior-work-and-open-questions).

## 5   A sharp two-level support bound

Consider g global existence tests. Each examines an input row and an
arbitrary Boolean function of l local existence queries in its world.
The local queries inspect one row at a time. Any Boolean combination
of the global answers is allowed.

**Theorem 3.** A nonempty input has a subteam preserving the report
of size at most g(l+1). For g=0 the report is empty. To preserve
nonemptiness itself include it as a global query.

Retain a witness for each true global answer, using arbitrary rows for
unused slots. In each retained world retain one witness for every true
local answer. False local answers remain false on restriction. Thus
every retained row has its old local answers. No global query gains
a spurious witness and all successful queries retain one.
[Support.twoLevel](Support.lean) formalizes the equality, including
arbitrary functions of the local bits. Sharpness uses g private worlds,
each with a distinguished row and l separate local witnesses. Global
query k asks for its own distinguished row and all l answers. Every
row is essential. Support.tight checks the underlying forced slots.

For common initial domains per world with globally fresh writes and
value descent, initial identities remain immutable. All comparisons
and pruning within later calls stay inside a single original row's
descendants. Freeze global and per-world decisions. Every intermediate
state is then a union of origin contributions. Each test of nonemptiness,
uncoveredness or world support asks whether some origin contributes.
Singleton-fiber subcalls are intrinsic computations on one row.
To obtain nonadaptive tests, unroll the finite syntax and specialize
each world query to every possible earlier global and local answer
vector. These are fixed row predicates. Do the same for global queries,
allowing their predicates to read the resulting world bits. Induction
in call order reconstructs each actual answer from that report.
This supplies finite g and l depending only on the expression.
The sharp bound is in report parameters. Optimal dependence on the
size of unexpanded formulas remains open. The interpreter-to-report
argument is written, not a general Lean compiler.

## 6   Decision complexity

The [companion proof](ComplexityX.md) derives NP-completeness for
directional separation with one fixed formula. It uses only one
initially occupied register and a fixed set of extensional relations.
This distinguishes choosing a subteam from evaluating a fixed formula
on a given team. It also explains why positive support deletion alone
does not solve the unrestricted problem. The combined problem with
the formula supplied as input has a PSPACE classification under the
finite encoding stated there.

## 7   Prior work and open questions

The review searched for subteam enumeration, inclusion and exclusion,
dynamic reassignment, fixed-formula model checking, discourse referents,
modal invariance and bounded-height kernelization. We screened primary
texts, abstracts and relevant passages. The comparisons below delimit
the claim. This is a targeted review rather than evidence of priority.

* [Elliott & Sudo](https://doi.org/10.3765/sp.18.2) supply the motivating
  semantics. Their (54), (61), (73), (96) and (132) must be distinguished.
  The construction uses ordinary conjunction and tests both disjunctions.
* [Groenendijk, Stokhof & Veltman](https://stokhof.org/wp-content/uploads/2017/06/groenendijk-stokhof-veltman_cm.pdf)
  discuss why global reassignment differs from systems that introduce a
  new discourse peg. [Brasoveanu](https://abrsvn.github.io/files/LoLa_9_Brasoveanu.pdf)
  studies plural information states. Our partial-row result transfers
  to neither alternative automatically.
* [Galliani](https://arxiv.org/abs/1106.1323) develops inclusion and
  exclusion in team semantics. [Hannula & Hella](https://arxiv.org/abs/1903.10706)
  connect maximal support to graph cycles. [Haak et al.](https://arxiv.org/abs/2006.06953)
  distinguish minimal and minimum solutions. The new candidate here is
  the particular bilateral implementation and the cost of shared links.
* [Modal model theory](https://www2.mathematik.tu-darmstadt.de/~otto/papers/Chapter5_30_11_05.pdf)
  provides bounded morphisms. [Gajarský & Hliněný](https://arxiv.org/abs/1204.5194)
  develop bounded-height tree kernelization for stronger logics. The
  application here exploits the absence of counting in the translated
  queries to retain one copy per type.
* [Dynamic epistemic logic complexity](https://arxiv.org/abs/1310.6406)
  already includes PSPACE phenomena for event models. The computational
  problem here compares two updates on a selected subteam.

The key open linguistic test is whether independently motivated discourse
produces a comparable pair after referent introduction. The synthesis
argument uses a predicate table encoding the desired result and a reset
whose only purpose is to erase an identifier. A study should contrast
reuse with a fresh referent, separate false from undefined responses,
control lexical plausibility and include a continuation testing reference.
Until such evidence exists, these results diagnose an architectural choice
in bilateral semantics. No empirical counterexample to the source paper
is claimed.

# When does a lost distinction force a large linguistic counterexample?

Research manuscript for independent review · Phase XIV · 27 December 2026

[Proof and replay ledger](VerifyXIV.md) · [Linguistic review protocol](ReviewXIV.md)

## Abstract

Consider information states consisting of worlds paired with partial
assignments. Compare a bilateral update with an alternative that suppresses a
negative answer if a positive answer extends the same input. How many records
must be retained to exhibit disagreement? Two quantities matter. One counts
old register values merged by an update. The other counts unresolved atomic
judgments on a minimal record. For a uniform reset on separated inputs,
two old values give a forest of stars with an exact modal compression bound.
Three already admit arbitrarily large minimal reversals. Independently,
at most two unresolved tests per minimal record give a sharp bound of five
for the underlying pruning comparison. Three unresolved tests on a single
referent suffice for unboundedness. The results locate a mathematical
sensitivity of the proposed repair. Their relevance to ordinary anaphora
depends on how listeners represent incomplete records and on what persists
after a change of name.

## 1. Objects and scope of the claims

A possibility is a pair (w,g) with a world w and partial assignment g.
Write p ≤ q if the worlds agree and q preserves every value defined by p.
A team is a set of possibilities. Distinct possibilities in a separated team
have no common extension, even outside the team. A restriction keeps a subset
of the rows in a fixed model, including its original entity domain and
predicate interpretations. Recompute the sentence after restriction.
Witness size is minimum cardinality among nonempty successful restrictions.
A failure to find any witness is distinct from a family of arbitrarily large
finite minima.

There are three comparisons. Keeping them separate is central to the result.

1. For a modal query about the post-reset order, preserve the complete set of
   realized local modal theories over a fixed palette.
2. For strict atomic tests, retain a raw negative somewhere while suppressing
   every negative by shared positive support. This is the **core** comparison.
3. For a complete sentence, require that the native reading return every
   random extension positively and nothing negatively, and that Joint return
   nothing positively and every original input negatively. These outputs
   entail root assertability when the outer name is fresh and the entity
   domain is inhabited.

The first is a uniform compression problem. The second is the source of the
obstruction. The third places it inside a bilateral sentence. The counts
in the second problem refer to the main world. An independently required
second-world anchor adds one row.

## 2. Operators

Write A⁺ and A⁻ for the positive and negative outputs on a given team.
The unknown inputs have no descendant in either output. A strict unary
test P(x) returns a row positively if x is defined and P holds of its value
at its world, negatively if x is defined and P fails, and in neither cell
when x is absent. Negation exchanges the signs. Strong Kleene sequencing
runs the right expression on each left cell and combines the signs by
the strong Kleene conjunction table. In particular its positive path is
ordinary sequential application.

For native existential introduction, first assign each possible value
to the bound register, then run the body on that pooled team. Its positive
output passes through. Retain an original row negatively if some negative
body row extends it and no positive body row does. These are Linglib's
[exists_ and lower-closure clauses](../Linglib/Semantics/Dynamic/Bilateral.lean).
The world-projection criterion of [Elliott and Sudo, (45)](https://doi.org/10.3765/sp.18.2)
is different. One positive output in a world vetoes denial at every parent
there. Our principal Lean comparison uses the native assignment criterion.

For possibility, use the test that broadcasts an inhabited positive
output to the entire input, with native negative broadcast when every
input has a negative descendant. The research alternative [Joint](Joint.lean)
guards negative possibility by absence of positive output, computes candidate
existential denial using the random fibre of a single parent, and prunes
negative outputs. Pruning keeps the positive set unchanged. It removes any
negative that is itself positive or that shares an input ancestor with a
positive output. A negated possibility of a negation is written □.

For a test returning only input rows, the second deletion condition includes
the first. A negative x for test k disappears exactly if

    ∃ a,y ∈ S,  a ≤ x ∧ a ≤ y ∧ positive(y,k).

The witness a must be selected. A common partial assignment outside S is
insufficient. This distinction makes the size question substantive.

## 3. Structural compression and multiple writes

Suppose a block of registers is replaced by constants and the diagnostic
only inspects the final order and stable labels. Old tuples with the same
retained information form a class. A retained code must be constant along
every post-update comparison. For example, a total retained identifier
cannot change along an extension. An absent value in a retained partial
register need not have this property.

**Theorem 1.** If no retained class merges more than two distinct old
tuples, every output has at most one strict predecessor. With L labels the
exact worst-case number of rows needed to preserve all local theories is

    K(L) = L (2^L + L 2^(L−1) − 2),  L ≥ 1.

The language has Boolean operations, existential ascent and descent along
the reflexive order, and existence anywhere. Labels in the sharp lower
bound are arbitrary stable point labels.

**Proof.** Two origins below one output with equal old tuples agree on
all the lost information. Restore that tuple to the upper row. It extends
both origins, forcing equality. Three distinct output rows in one principal
downset would thus need three old tuples in one retained class. The order
is a disjoint union of stars and isolated points.

Collapse each monochromatic component to a point. In a remaining star
of root label r, keep one leaf per leaf label and one star per pair (r,S)
with S the set of leaf labels. A deleted point maps to a retained point
of its type. The map preserves labels and edges, is onto and lifts both
directions of the order. The modal induction includes global existence.
For each r there is one singleton, and a cost of 1+|S| for each S other
than the empty set and {r}. Summing yields K.

For sharpness take all those components together. A root with a differently
labelled successor is definable by its own label and one upward test.
A leaf of label l is detected below such a root's upward search by
requiring l and failure of the corresponding root test. Descending to
a root of label r and testing for an l leaf recovers the complete leaf
set at every point of the component. The remaining singleton points are
distinguished by label. The K realized local theories are pairwise
different. Any frame representing all of them needs at least K points.

Realize each canonical component by giving its points a common component
identifier, with a different value across components. Give each leaf an
additional unique child value. Old seed 0 for roots and 1 for leaves makes
the original possibilities incompatible. Resetting that seed realizes
the star order. This last encoding uses arbitrary point labels. A specific
lexicon might realize far fewer patterns. ∎

[Compress](Compress.lean), [CountXIV](CountXIV.lean) and [Sharp](Sharp.lean)
mechanize the modal map, numerical injection and lower bound for frames
realizing all local theories. [TraceXIV](TraceXIV.lean) handles tuples.
The concrete realization of every abstract lower-bound frame by an
assignment model is the written construction above.

With one binary register the bound always applies. Two erased binary
registers suffice to realize three old tuples 00, 01 and 10. Assign these
to the three seed classes in §4. Equalizing both registers has the same
final order as the ternary reset. Equalizing only one leaves at most two
old tuples per surviving code. More generally the third tuple permits an
unbounded family if the input class admits the incidence construction.
A particular three-way collision does not imply a large minimum.
The theorem excludes intervening tests, destructive writes in the
observation language and history-sensitive labels.

## 4. Native reversal from a separated input

For positive n divisible by six, take n stations Vᵢ and n segments Lᵢ in
world 0. Segment i joins i to i+1 modulo n. Use tags a,b for even and
odd segment indices. Each segment carries just its tag, each station
the two incident tags. In addition every station has seed 0, even segments
seed 1 and odd segments seed 2. An anchor in world 1 has seed 0.
The anchor has no tags or roles. Before reset these rows are separated.

Station i records 0 in role i mod 3 and 1 in role (i−1) mod 3.
Other roles are absent. Segments carry no roles. Let Pₖ assert that
role k equals 1. Let R bind the seed to 0 and O distinguish world 0.
Take the fixed expressions

    B = ¬((□P₀ ∧ □P₁) ∧ □P₂)
    F = ∃z (◇(R ∧ B) ∧ (◇O ∧ ◇¬O)).

Here z is fresh. In the native theorem O is a world test. Thus z is
vacuous for the world test, while its binder changes the evaluation of
negative support. The finite executable version reads O(z), constant
across dates within each world. This is a material condition.

**Theorem 2.** On this generated input the only nonempty subteam realizing
exclusive reversal for F is the entire team. Its cardinality is 2n+1.

**Proof.** On the positive path through R, every date value produces a
copy with common seed. Different dates cannot share a selected ancestor.
A station's outgoing role is its only negative. On that role the preceding
station does not supply a positive. The next one does. Two distinct
stations share a selected ancestor exactly through their common selected
segment. A station's denial disappears precisely when its outgoing
segment and next station are both present. The old three-box test has a
positive hit iff a station occurs. Joint has a positive hit iff some
station lacks that segment or successor. Starting at any station,
absence of such a defect forces the entire cycle.

The outer possibility restores the input rows of the test. The world
split requires the anchor. Every parent on the full team has native
positive descendants. In each singleton-origin fibre the world split
is uniformly negative, regardless of the other conjunct's status.
There is no pooled Joint positive on the full team, leaving all local
denials in place. This proves both signed claims. ∎

[Concrete](Concrete.lean) discharges the earlier Layout hypotheses from
actual partial assignments, proves separation and supplies an injective
enumeration with range the entire team. [History](History.lean) proves
reachability by six fresh updates from empty assignments in both worlds.
It uses extensional tests for membership in successive projections of the
target, in the order seed, two tags and three roles. Earlier values determine
whether the next field is absent. The positive disjunction either retains
a completed prefix or extends it by a permitted value. This is a native
positive history using target-specific tables. It establishes realizability
under that generator. It does not derive the tables from lexical meaning.
The finite adjacency-based generator is a separate implementation.

The reset on the Joint side in the native expression is pruned as a unit.
It has the same positive map as Joint's compositional seed introduction.
The scope equivalence uses only this positive map. Equality of reset
negative sets is neither assumed nor proved.

## 5. A second threshold for strict predicates

Consider any finite nonempty team with tests indexed by k. Their positive
and negative sets are disjoint and both persist along extension. Call
a pair (x,k) a denial if test k is negative at x. It is covered if there
is a selected a below x and a selected k-positive y above a. Call a team
successful when there is a denial and every denial is covered.
This is the positive disagreement condition for the core three-box
comparison. It is not a characterization of all possible sentences.

Count gaps at a point by the number of tests having neither sign there.
It suffices to bound the gaps at **minimal points in the successful
team**. An arbitrary restriction might create new minimal points.
Apply the hypothesis to the team under consideration. For persistent
tests, extending a row cannot introduce a new gap.

**Theorem 3.** For the core comparison, the following bounds are sharp.

| Maximum gaps at a minimal row | Largest possible minimum |
|---:|---:|
| 0 | No successful team |
| 1 | 3 |
| 2 | 5 |
| 3 | Unbounded |

**Proof of the upper bounds.** A minimal row has no negative test.
Otherwise its only possible supporting ancestor is itself, so persistence
would transmit its denial to the purported positive witness. Replace each
supporting ancestor by a minimal row beneath it. Every denial at x is
then a gap at that ancestor. With no gaps, a denial is impossible.
With one gap k, the positive witness y above that ancestor is positive
on every test. Thus x, the ancestor and y suffice.

Now allow two gaps. Suppose a selected supporting triple consists of a
minimal a and two extensions x,y, with x negative and y positive on k.
If y has a denial j, then j differs from k and both are gaps at a.
Consequently y is positive on all tests except j. To cover y's denial
choose a minimal b below y and a j-positive z above b. The triple y,b,z
already succeeds. For each test other than j, y is positive. For j, z
is positive. The shared b covers all denials in the triple.

Otherwise every positive witness to a covered denial is free of
denials. Choose any x with a denial. There are at most two denials at x
since they are gaps at any minimal ancestor. Retain x and at most two
supporting triples, each contributing at most two further points. All
denials in the retained team occur at x and remain covered. This proves
five. [Gaps.five](Gaps.lean) checks the general argument for well-founded
orders, including the case of arbitrarily many test indices.
[StrictXIV.strictFive](StrictXIV.lean) instantiates the sign assumptions
using native strict unary predicates. ∎

**Sharp examples.** For one gap take an empty assignment, x=0 and x=1
with test x=1. For two gaps use tests x=1 and y=1 and these five rows.
A dash indicates absence.

| Row | a | b | x | y |
|---|---:|---:|---:|---:|
| Joint denial | 0 | 1 | 0 | 0 |
| First ancestor | 0 | — | — | — |
| Second ancestor | — | 1 | — | — |
| First positive | 0 | — | 1 | — |
| Second positive | — | 1 | — | 1 |

Only the first row has denials. Each needs its own positive and its
own ancestor. No smaller subteam succeeds. These examples concern the
post-reset order. The checks enumerate every subset.

**Three gaps on one referent.** Replace the role columns of §4 with a
single register x defined only at stations. At station i its value is
i modulo three. Test Pₖ on x using extension {k,3} for k=0,1,2. Value 3
satisfies all tests and is absent from the selected rows. Thus the
predicates are jointly satisfiable in the model. In the selected resolved
profiles exactly one is true. Each segment leaves x unresolved.

Station i denies both other tests. To cover the denial of the successor's
colour, a selected positive station sharing a selected ancestor is needed.
Among the two neighbors only the successor works. This forces the outgoing
segment and next station. Conversely the full cycle covers both denials
by the two neighbors. This proves the unbounded line of the table, with
2n main-world records and one anchor for sentence-level exclusive reversal.

[SingleXIV](SingleXIV.lean) proves both directions at the level of selected
indices and shared incidence. [audit_xiv.py](audit_xiv.py) executes the
four-step fresh history and signed formula. The one-register version's
translation from concrete native assignments to that indexed theorem
is written here, separate from the fully native three-role construction.

Counting undefined variables would miss this result. A single unresolved
value generates three gaps. Conversely, selecting three paraphrases of one
predicate does not produce the construction. The resolved alternatives
must supply the differentiated truth profiles used in the proof. If every
test is evaluated at every minimal input, this mechanism disappears.

## 6. Finite-domain data complexity

The selection problem here asks for a nonempty native positive output
and an empty Joint positive output. It does not impose the full exclusive
reversal of §4. The reduction has one world and two registers. Let C be
the number of indexed clauses, at least one, and m the number of variables
in a densely numbered monotone SAT instance. Each clause contains literals
of only one sign. Empty clauses are permitted.

Use a domain of 4(C+m)+1 entities including unselectable code zero.
The available rows assign only x. Clause i has two codes 4i+1, 4i+2.
Variable j has codes 4j+3, 4j+4 for its positive and negative literals.
The following fixed expression realizes a relational filter under Joint.

    M_R = ¬∃z (x=z ∧ ∃x R(z,x)).

Its positive rows are those selected codes with no outgoing edge and
no incoming edge from a selected code. The equality copies the previous
value of x. Outgoing edges defeat singleton denial. Incoming edges remove
candidate denials in pruning. To test missing producers at only some
targets, give every non-target an edge to zero. The first two filters
force both copies of each clause around a cycle, starting with the
first clause's first copy. The third checks positive clause satisfaction.
The fourth checks negative clauses after a preliminary filter removes
positive tokens and the negative mates of selected positives.
The four existential reports are combined by de Morgan disjunction.

A directional gate tests the first code, then rebinds x under a
tautology. Call this Q. The comparison requires possibility of the first
code and the disjunction of the defect report with □Q ∧ ◇¬Q. Joint
cannot pass the latter gate. The original gate succeeds when the first
code and a second-copy code are selected. Defect avoidance with the
first code present guarantees the latter. The surviving positive tokens
specify a satisfying valuation. Conversely a valuation supplies tokens
and a complete clock with no defect. Details and the exact syntax appear
in [FiniteSAT](FiniteSAT.lean).

To restrict the previous unbounded relational specification, retain all
edges in the finite square and add an edge to zero for every producer
with any outgoing edge. This preserves the existence of outgoing edges
and every incoming test on a selectable target. [TablesXIV](TablesXIV.lean)
proves that the extra flags are computable by row disjunction over the
finite square for these relations. An unused clause code in the square
may exceed the actual clause count. Interpret out-of-list occurrence
bits as false and supply any fixed sign there. The logical equivalence
does not depend on these bits.

**Status.** [FiniteSAT.subteam](FiniteSAT.lean) proves the semantic reduction
for the finite entity type and every subset of the native input. The
storage inequality bounds ten Boolean matrices plus a selection vector
by 255(C+m)² logical entries. It excludes evaluator and source storage.

For the written complexity argument, ordinary CNF reduces to monotone
CNF by replacing each negative literal with a fresh positive proxy for
the variable's complement and adding a positive and a negative binary
clause per variable to force opposite truth values. An independently
satisfiable fresh unit constraint handles a zero-clause input by extending
the variable set. Constructing the fixed number of tables takes polynomial
time by scanning finite codes and explicit incidence lists. For membership,
guess the selected rows. With two registers and d entities there are at
most (d+1)² partial assignments in one world. Atomic evaluation, scans
of descendants and union are polynomial in this number. Each singleton
evaluation introduces another polynomial factor at fixed syntactic depth.
The result is a paper proof of NP-completeness under explicit finite
encoding. Source hardness, polynomial construction and the evaluator
running-time argument remain outside the checked resource model.

## 7. Originality and scope

The relevant precedents answer different parts of the question.

* [Elliott, Donkey disjunctions and overlapping updates](https://doi.org/10.3765/v5jhc728)
  and [Elliott and Sudo, Free choice with anaphora](https://doi.org/10.3765/sp.18.2)
  motivate the bilateral comparison. The latter explicitly discusses
  destructive reassignment in footnote 12 and qualifies its first-order
  treatment of generalized quantification in footnote 31.
* [Charlow, Where is the destructive update problem?](https://simoncharlow.com/papers/DESTRUCT.pdf)
  asks what prediction follows from losing a particular indexing link.
  His question applies directly to our history construction.
* [Goranko and Otto, Model Theory of Modal Logic, §2](https://www2.mathematik.tu-darmstadt.de/~otto/papers/MTML050817.pdf)
  give the bounded-morphism machinery behind the compression proof.
  [Gajarský and Hliněný](https://doi.org/10.4230/LIPIcs.FSTTCS.2012.112)
  give a broader bounded-height tree reduction framework.
* [Galliani and Hella](https://doi.org/10.4230/LIPIcs.CSL.2013.281)
  connect inclusion logic and greatest fixed points. [Haak et al.](https://arxiv.org/abs/2006.06953)
  already distinguish minimum from inclusion-minimal teams and study
  enumeration complexity. Minimum team size is an established problem.
* [Kalomoiros and Schwarz](https://doi.org/10.3765/plsa.v6i1.4989)
  provide a precedent for separating presupposition projection from
  general processing effects in disjunction judgments.

The targeted search identified no exact match for the joint restrictions
on reset classes, strict undefined tests and minimum disagreement under
shared-ancestor pruning. It does not establish priority. The most useful
claim to put before a reviewer is the second threshold in §5. Its statement
makes no reference to the implementation. A direct prior result on
partial colourings of ordered sets or constrained inclusion dependencies
would materially change the novelty assessment. The modal induction,
pumping arguments and the general notion of team minimization should be
credited to established work.

The main empirical vulnerability is the representation of unresolved
alternatives alongside resolved extensions after an identity change.
The proof also relies on how Joint treats singleton fibres. Alternative
discourse theories can retain identifiers, redistribute information, or
reject an attempted reference before these comparisons occur. No claim
about speaker judgments follows from mathematical satisfiability.

# Which witnesses survive a negative existential?

Fork research note, 27 December 2026. This is separate from the proposed change to
[the 2023 study](https://github.com/fraware/linglib/compare/b79990d4b4cdd6de671941cdd9b0646d841fc457...12663d680f1a5361bbf1520049aabfdb35d8965b).
The main question is whether two witnesses available somewhere in a context
support one sequential conjunction.

## Fixed readings

1. [Elliott, SALT 33, pp. 673–675](https://journals.linguisticsociety.org/proceedings/index.php/SALT/article/download/33.033/5258/11761#page=8)
   uses subsistence in (20). The prose before (21) suggests preservation of old
   values. The displayed condition asks for domain inclusion at the same world.
   [Groenendijk, Stokhof and Veltman, Definition 2.8](https://stokhof.org/wp-content/uploads/2017/06/groenendijk-stokhof-veltman_cm.pdf)
   explicitly includes assignment inclusion in a richer system with pegs. This supports
   the value-preserving reading. Linglib already records the discrepancy in
   [ex-21](../checks/elliott-2023.toml).
2. [Elliott and Sudo, 2025, pp. 16–17](https://semprag.org/index.php/sp/article/download/sp.18.2/sp.18.2/13607#page=16)
   project both scope updates to worlds in (45). At a given world a single positive
   witness rules out the negative existential for all input assignments there.
   This test differs from the later definition of descent used to detect failure.
3. For the argument below, only the first-order instantiation in their §5.2 is at
   issue. Evaluate the conjunction in (117) by positive sequencing (58), with the
   premise using their final modal disjunction (96). A weaker, metalinguistic
   reading checks each possibility claim separately on the initial context.
   The two readings have different predictions.

## A closed linguistic diagnostic

Consider the specified reading of “At least one student solved none of the problems.”

    ∃y (A(y) ∧ ¬∃x R(x,y))

A restricts to students. R includes the problem restriction. Start from the empty
assignment in one world, with a nonempty individual domain. Each index is bound
once. The observable is whether the positive output is nonempty.

| Student population | Value-preserving | Domain inclusion | World filter |
| --- | --- | --- | --- |
| Empty | No | No | No |
| Each solved something | No | No | No |
| None solved anything | Yes | Yes | Yes |
| One solved something and one solved nothing | Yes | No | No |

[Scope.lean](Scope.lean) proves the four cases uniformly. The local reading needs
one student with no solution. The global reading needs students and excludes every
solution by a student. Domain inclusion pools all candidates because their domains
are equal. The results diverge exactly on mixed populations. This distinguishes
Linglib's interpretation from the world filter. It does **not** separate the
literal display in (21) from (45) on these inputs.

[replay.py](replay.py) checks 4,164 models with one to three individuals. The
disagreement counts are 0/4, 6/64 and 504/4,096. They follow independently from
inclusion-exclusion. With n individuals and m = 2^n possible object rows per student,
each potential subject contributes m possibilities if excluded, one if included
with no object and m−1 if included with an object. The mixed count is
`(2m)^n − (2m−1)^n − (m+1)^n + m^n`.

## Testing the paper's own example

In [§5.2, (116)–(121)](https://semprag.org/index.php/sp/article/download/sp.18.2/sp.18.2/13607#page=38),
R(y,x) expresses reading a novel and B(y,x) reporting on it. Use the paper's
simplified interpretation of the quantifiers. Write φ(y) for ¬∃x R(y,x).
The premise universally quantifies the modal disjunction of φ and B. The proposed
conclusion first introduces a student satisfying φ, then introduces a student
satisfying ¬φ followed by B. Negation twice restores the reading witnesses, by (49).

| Context with two students and two novels | Contribution via φ | Contribution via reading and reporting | Premise retains world |
| --- | --- | --- | --- |
| World 0, nobody reads | Yes | No | Yes |
| World 1, all students read and report on all novels | No | Yes | Yes |

The two rows form **one context**. Equation (96) tests whether each contribution
is nonempty across that context. Neither world has an unreported reading pair.
Both survive (119a). Each singleton context fails the modal test.

Now apply (58) to the conclusion. Its first conjunct keeps only world 0 by (45).
The second requires a reading pair, so the positive result is empty. In fact,
for arbitrary input states the first update removes every world in which the
second update could introduce the required pair. The failure survives renaming
the second student binder to a fresh index.

* [Modal.lean](Modal.lean) gives a reduced calculation by worlds. For inhabited
  sorts, a world survives exactly if it belongs to the input, some input world
  has no reading pair, some input world has a reported reading pair, and every
  reading pair at the retained world has a report. The theorem `sequential_empty`
  works directly on world–assignment pairs.
* [Instance.lean](Instance.lean) independently reconstructs the premise on
  Linglib assignments. `premise_eq` proves that the two-world input is a fixed
  point. `contrast` proves that the positive conclusion is empty on the input
  and after the premise. The proof quantifies over the relation used for
  presupposition failure and over the second student index.
* [bilateral.py](bilateral.py) implements both signs and failure directly from
  (43)–(45), (49), (58), (61), (91)–(92), (96) and duality. In the example the
  premise has no negative or undefined output. The conclusion has negative
  support at both worlds and no failure. This last assertion is a finite
  computation. Both descent readings and both indexings pass.

Consequently, the instantiated inference fails under preservation of nonempty
positive output, inclusion of positive worlds, and fixed-point acceptance in
this example. These tests are explicit choices. They do not determine every
possible meaning of the paper's entailment symbol. In particular, both separate
possibility claims **do** hold at the input. If that is the intended reading,
the distinction is between that weaker result and the sequential formula in
(117). Footnote 31 explicitly limits the first-order treatment and points toward
plural semantics. The result does not adjudicate such a treatment or the general
free-choice analysis.

## Independent finite controls

[modal.py](modal.py) enumerates 2^16 pairs of reading and report tables on two
worlds, two students and two novels. It checks outputs against set formulas and
checks the repeated and fresh second binder. Each row uses the same models.
The last three rows are interventions on this formula alone.

| Denial test | Nonempty contributions required | Positive premise | Of those, empty positive conclusion | Of those, a premise world lost |
| --- | --- | ---: | ---: | ---: |
| World | Context | 5,600 | 5,600 | 5,600 |
| World | Each world | 0 | 0 | 0 |
| Assignment | Context | 26,000 | 5,808 | 10,400 |
| Assignment | Each world | 18,880 | 0 | 0 |

An independent count checks the first row. Choose which world has no reader
(two ways), any report table there (16 ways), and at least one reported reading
pair in the other world (4^4 − 3^4 = 175 ways). The no-reader world always
survives. The product is 5,600. Of these, 2 × 16 × (3^4 − 2^4) = 2,080 retain
both worlds. In the remaining cases the reporting world is filtered out by an
unreported pair. Repeating the premise then loses even the first world.

The second row is vacuous. Changing denial alone leaves a cross-world problem.
Changing both operations restores inclusion here at the cost of changing which
contexts satisfy modal disjunction. No general repair or empirical preference
follows from this enumeration.

## Originality and linguistic evidence

[Upstream PR 6258](https://github.com/linglib-community/linglib/pull/6258) already
established the projection counterexample and the uniform case. The candidate
adds the exact condition for every relation. It claims no discovery of the
counterexample. The distinction between pointwise and collective update is also
established in [Groenendijk and Stokhof, Definition 3](https://stokhof.org/wp-content/uploads/2020/09/groenendijk-stokhof_ttds.pdf).
[Hofmann 2025, § on bilateral accounts](https://semprag.org/index.php/sp/article/download/sp.18.3/3109/13739#page=47)
discusses partial familiarity in earlier BUS. [Charlow](https://simoncharlow.com/papers/DESTRUCT.pdf)
discusses destructive assignment and competing indexings. Footnote 12 of Elliott
and Sudo explicitly allows overwriting. None of these observations licenses a
particular reindexing of an English sentence.

The strongest candidate for an original observation is the joint consequence
of (45), (58), (96) and (119) for (117) under the paper's own (120).
Targeted searches for the schema, the paper title with corrections or critiques,
BUS and negated existentials, and dynamic distributivity located no earlier
statement of this exact result. This is a bounded search of public sources.
Unindexed work, other terminology and author clarifications remain open.

For a judgment study, begin with a fixed scoreboard of named students and
problems. Cross mixed, all, none and empty populations with the target above,
a control explicitly saying no student solved anything and an affirmative
existential. Include a second phrasing with an explicit restrictor. Check that
participants identify the students and the problems before scoring. Balance
names and row order. Separate truth judgments from acceptability and pronoun
resolution. In a separate task, present the two-world story as uncertainty over
two classrooms and ask independently what is possible and what must hold jointly.
Do not collapse a yes to each possibility into a yes to their conjunction at
one world. No participants have been tested. Any broader interpretation needs
a compositional analysis of the determiners, the intended scope, plural alternatives,
and expert review of the consequence relation.

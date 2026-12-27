# Which lexical distinctions force large witnesses?

Phase XV research note · 27 December 2026 · [Prior definitions](PhaseXIV.md)

## Result

Fix three strict unary predicates and one shared argument register. In a
world w write the truth profile of e as three bits in predicate order.
Over arbitrary finite teams of partial assignments with enough auxiliary
registers, minimum successful subteam sizes are unbounded **if and only
if some single world realizes 100, 010 and 001**. Otherwise every success
has a witness of at most three rows. Some lexicons admit no success at all.

The quantifier over teams matters. A given team in a rich lexicon might
already contain a three-row witness. The converse construction chooses
a family of teams. Its auxiliary register type is fixed and countable,
and the number of used provenance tags grows. The semantic argument
register is the same at every size. The classification concerns the
pruning comparison below, not every sentence, anaphoric theory or
generating discourse. The result is a candidate contribution. Priority
and independent semantic validation remain open.

## What counts as a witness?

Use Linglib's assignment-extension order within worlds. Reevaluate every
test on each selected subteam S. Require at least one original negative
output and no negative output for any of the three individually pruned
tests. The proposed Joint.prune deletes a denial at x if an input a below
x has a positive extension y for the same test. Both a and y must belong
to S. For strict pred1, simultaneous positive and negative membership
is impossible. [ReferenceXV.restrict](ReferenceXV.lean) proves equivalence
on arbitrary subsets with the signed coverage condition of Phase XIV.
This is a comparison of native atomic updates with our proposed repair.
The repair is not attributed to the paper.

## Necessity and sufficiency

Suppose no winning triple exists. A resolved denial must fail at least
two predicates. If it failed only one, its positive witness and their
shared ancestor would form a winning triple with it. For each denial,
its positive witness must itself deny something, since an all-positive
witness would again suffice with the ancestor and the original denial.
Thus the positive witness satisfies exactly one test. Apply the argument
to its other two denials. All three profiles occur in one world because
each step goes down and back up the same world's extension order.
[LexicalXV.profiles](LexicalXV.lean) proves this even on infinite inputs.
[ReferenceXV.collapse](ReferenceXV.lean) transfers the conclusion to
native updates on the actual three-row restriction. No minimal-point
assumption is needed in this direction.

Conversely choose one individual of each exclusive profile. Arrange n
resolved records in cyclic order for positive n divisible by three.
Repeat the three individuals in order. Each resolved record carries a
private tag and the two tags of its incident links. Each unresolved link
record carries only its own link tag. Tags take the same fixed filler
value. A link extends upward to exactly its endpoints among resolved
records. One neighbor is needed for each missing positive. Hence a single
denial forces both neighbors and both links, then the entire cycle.
[CycleXV.minimal](CycleXV.lean) proves native success exactly for the full
input among all restrictions. [CycleXV.large](CycleXV.lean) injects Fin n
into any successful restriction. The explicit input has 2n rows by tag
inspection. The lower bound n already proves divergence. No independently
assumed adjacency relation enters the native theorem.

This also yields a precise obstruction for lexical dependencies.

| Restriction within each world | Consequence |
|---|---|
| A entails B, or A and B are synonymous | 100 is excluded. At most three rows suffice. |
| A entails (B or C), with neither individual entailment | 100 is still excluded. Pairwise entailment tests alone miss this case. |
| Pairwise incompatibility | The exclusive profiles remain possible. Divergence follows exactly when all three occur together in one world. |
| A, B and C partition the entities into three nonempty classes in one world | Divergence even with exhaustive and exclusive alternatives. |
| All three profiles occur across worlds, never together | At most three rows suffice. |
| Additional individuals realize 111 or mixed profiles | They do not interfere with the chosen family under strict semantics. |

With a shared strict register and two predicates there is already a
three-row bound. A positive witness either satisfies both, or fails just
one and starts a winning triple. The general five-row example relies
on separately unresolved arguments. The gap count alone conceals this
difference.

## General gap bounds

The original 0, 3, 5, unbounded classification is for persistent disjoint
signs, counting gaps at minimal rows of a successful finite input.
[ReferenceXV.gap and one](ReferenceXV.lean) and [Gaps.five](Gaps.lean)
supply the upper arguments. For zero minimal gaps, descend below the
unresolved point obtained by gap. Persistence keeps that test unresolved.
Equivalently apply Gaps.block to a denial. This last inference is written
here. The existing [StrictXIV](StrictXIV.lean) bridge identifies gaps with
absent arguments. [SharpXV](SharpXV.lean) proves that the following native
team succeeds only in its entirety, with an injective exhaustive enumeration.

For each of m tests introduce one marker and one argument. The central
row sets every field to false. For test i retain its false marker alone
as a predecessor and its false marker together with its true argument
as the positive record. Only the central row denies anything. Each
denial forces its own two records. Taking m = 1, 2 realizes 3, 5. The
three-profile cycle supplies the unbounded case. These are modular
proofs. A single bundled theorem over numerical minima is not claimed.

## Reference policy as a falsifiable assumption

Keep positive evidence Y fixed and upward persistent. Recompute each
denial policy after every restriction. The following limits concern
three tests on well-founded inputs.

| Denial rule | Worst case |
|---|---:|
| Strict shared argument, resolved and false | Unbounded for the exclusive profiles |
| Every absence of positive evidence counts as denial | 4 |
| No selected positive extension exists for that test | 4 |
| Require the argument present everywhere before admission | No admitted success for strict shared reference |

The second rule loses negative persistence. The third is a local
support test, including when a point has no resolved extensions. It
does not quantify over all domain completions. Neither rule was assumed
to satisfy a general bilateral coherence theorem.

For either alternative, take a minimal predecessor a of a denial.
Every test needs a positive extension of a. Otherwise a denies that
test, and its own denial lacks a cover. Choose three such extensions.
For the second rule a retains a denial by persistence of positives.
For the third rule, reevaluation might leave no denial on these four
rows. In that case follow extensions from the first positive to the
second and then the third. Persistence yields an all-positive row.
Retain it with a and the original denial, which survives restriction.
[PoliciesXV](PoliciesXV.lean) checks both arguments. One unresolved
row and three incomparable exclusive positive records attain four under
both rules. Exhaustion of all subsets verifies sharpness computationally.

Full-domain completion is different. If every entity is a candidate
for an absent argument, each predicate varies in an exclusive-profile
world. Neither universal truth nor universal falsity holds at a missing
argument, by PoliciesXV.mixed. Resolved rows keep their usual readings.
This recovers the strict cycle under this particular candidate rule.
Restricting candidates to the two endpoints instead removes positive
support for the third predicate on each link. The local rule then fails
on the cycle. Conflating those candidate sets changes the conclusion.

## Linguistic discrimination before a large experiment

Elliott and Sudo, [Free choice with anaphora](https://doi.org/10.3765/sp.18.2)
(2025), discuss partial familiarity and assertability around (56), and
modal filtering in footnote 24. Undefined atomic predication, discourse
infelicity and the failure of a sentence-level assertion are distinct.
The all-arguments-present condition above is a deliberate experimental
control, not a reconstruction of their general assertability condition.

Use a school with instructors assigned one teaching language per shift.
Ask about *the instructor assigned to this shift*, holding the time and
assignment fixed. Contrast that with *speaks French*, where multilingual
speakers are ordinary. Obtain independent truth judgments for each
named person's three predicates. Vary the following information.

1. An attendance slip lacks a name. The only matching signed record
   identifies an instructor assigned all three classes in a separate
   multi-class condition. Strict predication leaves the blank unresolved.
   The absence rule denies each test there. The support rule denies none.
2. Exactly two records match. One teaches French and one Italian.
   Both exclude German. All-domain candidates include a German teacher
   on another shift. Ask whether the blank record rules out German,
   whether identity is recoverable and whether using *they* is acceptable.
3. Add a third matching German record, then move it to a different
   possible schedule. This separates pooled support from same-world
   accessibility. Check independently whether readers treat the records
   as alternative descriptions of one event or simultaneous events.

Collect separate responses for explicit falsity, uncertainty, lack of
a referent and infelicitous wording. Randomize predicate order, balance
names and sources, and include complete-record controls. A participant
who rejects the intended coreference supplies evidence about the model.
Report those responses separately and retain them in the primary sample.
A missing name alone establishes neither an absent semantic register
nor a failed presupposition. An overt indefinite already supplies an
antecedent under many analyses. Pilot the discourse interpretation before
using a sentence-level free-choice inference as the dependent measure.
See the [earlier review protocol](ReviewXIV.md). No participants or
independent reviewers have been contacted.

## Reproduction and limits

Run `bash Research/check_xv.sh` from the fork root using Lean 4.37.1,
its pinned dependencies, leanexport, leanchecker, nanoda_bin and
Python 3.10+. The recorded run used the native dependency closure via
LEAN_PATH, then rebuilt the research chain in a temporary directory.
The checker audits the new roots and rejects undeclared axiom dependencies
outside propext, Classical.choice and Quot.sound. Nanoda reports one
diagnostic printing axioms. Type checking and the explicit export audit
are separate checks. No full repository build or hosted CI claim.

[Executable tests](audit_xv.py) enumerate 256 sets of allowed profiles,
including the empty set as a boundary case. The finite elimination check
drops all-positive rows, which would form a triple adjacent to a denial,
and all-negative rows, which add no positive support. Iteratively delete
a profile when its remaining non-covering neighbors jointly miss a test.
Exactly 32 systems survive. This independently checks the finite profile
criterion. It does not enumerate all teams. The direct evaluator checks
64 and 4096 restrictions of the two cycles under each policy, 4096
four-station labelings against a neighborhood equation, and both sharp
stars plus a control.

Remaining work includes a fixed discourse generator with independently
motivated provenance, the full complexity proof from Phase XIV, and
external review. No claims of empirical confirmation or priority follow
from the machine checks.

The final export covered 28 new theorem roots and 2,052 declarations.
Lean accepted the export and Nanoda reported zero type errors. The three
listed axioms were the only ones found. The parent revision was
7266d0efc1e980158660b81f3244dcfef1fa9b6b.

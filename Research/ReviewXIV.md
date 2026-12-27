# Independent review protocol

Companion to [the manuscript](PhaseXIV.md) and [verification ledger](VerifyXIV.md).
Prepared for review. No invitations have been sent and no participant data
have been collected.

## Questions to decide before reading the proof

Give the formal reviewer the definitions in §§1–2 and the following problem.
Let signs persist upward in a finite partial order. A nonempty subset wins
when it contains at least one denial, and for every denial in that subset
some selected predecessor has a selected positive extension for the same
test. At each minimal point of the winning input at most two tests are
undefined. Determine the largest possible size of a minimum winning subset.
Ask for an example attaining the bound or a family disproving it. Repeat
with three undefined tests all reading one register.

Give the semantic reviewer the three existential denial clauses separately.
Ask which would be appropriate for a pooled body, which for a singleton
body and which preserve ordinary anaphoric accessibility. Present the
two same-world inputs x=0 and x=1 with the scope x=0 after binding fresh z.
Request signed outputs before showing the implementation. World pooling
denies neither parent. Native descent and Joint deny the second. Treat
any disagreement about the selected interpretation as a substantive
modeling issue.

## A proposed elicitation task

Use a bilingual training centre with a single instructor on each booking.
Three instructors in the relevant files each teach one of French, Italian
and German. Another instructor teaches all three but has no booking in
the selected files. Two independent sources disagree on whether the
centre opens on either of the two dates. One source says both dates are
open, the other says both are closed. Each record also has a provenance
code. Two schedules count as alternatives rather than two simultaneous
events.

A first pilot should test the discourse representation alone. Use a
shortened version before introducing the six-station cycle. For example,

> The Tuesday workshop has two surviving booking slips. The room log
> names Léa, who teaches French. The payroll copy names Marco, who
> teaches Italian. A third slip with the same room and time has lost
> the instructor's name. Staff have not decided whether it is a separate
> record or a partial copy.

Ask participants to reconstruct the alternatives and explain what they
would take “the instructor” to mean. Explicitly allow “I cannot tell”.
The formal premise is that a less informative row coexists with its
compatible extensions. Resolving the indefinite as one newly accommodated
person or inferring that the slip is a duplicate challenges that premise.
This short pilot has no prespecified signed reversal.

For the structural task use six resolved files with cyclic identifiers.
Keep a record-level data sheet available for reconstruction.

| File | Even tag | Odd tag | Instructor profile |
|---|---:|---:|---|
| 0 | 0 | 5 | French |
| 1 | 0 | 1 | Italian |
| 2 | 2 | 1 | German |
| 3 | 2 | 3 | French |
| 4 | 4 | 3 | Italian |
| 5 | 4 | 5 | German |

Include six partial slips, each recording one tag only, with instructor
unresolved. The three provenance values distinguish resolved files,
even-only slips and odd-only slips. The alternative closed-world source
contributes one unresolved row. The displayed file numbers are row
references for the researcher. Persistent participant-facing unique IDs
would themselves protect the identities and change the prediction.

Vary what happens to provenance when staff answer the query.

* **Retained.** They can still look up the original provenance.
* **Relabelled.** One batch name appears on screen. A lookup table still
  distinguishes the original three sources.
* **Merged.** Only the batch name remains. The lookup table is destroyed.
* **Broken cycle.** The same merge occurs after removing one partial slip.
  Counterbalance the removed tag and use an unrelated filler slip in a
  separate length control. Check its modeled effect before inclusion.

The model predicts preservation under relabelling only if the accessible
lookup contributes a distinguishing coordinate. A common display label
alone has no formal force. Keep the scheduling report stable across
conditions. Counterbalance instructor names and the mapping of languages
to record types. Rotate predicates and conjunct order. Test each item in
isolation before presenting the conjunction.

Candidate prompts, subject to independent paraphrase checks, include

> Is it settled that the instructor teaches French? Is it settled that
> the instructor teaches Italian? Is it settled that the instructor
> teaches German?

> It isn't settled that the instructor teaches all three languages.

> There is a day when the centre might open and might stay closed, and
> it is possible that at least one of the three language claims about
> the instructor is still unsettled.

These prompts are deliberately separated. The first elicits individual
judgments. The second risks a single wide box or collective reading.
The third risks a metalinguistic interpretation of uncertainty. None is
assumed to translate automatically into the full formal diagnostic.
The intended scope is a single date over the possibility of the reset
and the three-box test, conjoined with two conflicting opening possibilities.
If respondents take the record change to be a completed prior event,
code that reading separately. A sentence-level judgment should enter
the decisive comparison only after the mapping has been validated.

## Predictions and failure modes

| Intervention | Core prediction | Sentence-level prediction under the stipulated scope |
|---|---|---|
| Identity remains accessible | At least one exposed denial | Both readings positive |
| All three codes merge and cycle remains intact | Every denial covered | Native positive, Joint negative |
| Remove one necessary partial record | At least one exposed denial | Both readings positive |
| Eliminate opening uncertainty | The core need not change | The positive world gate fails |
| Resolve every partial referent | No shared support for opposite signs under persistence | The proposed reversal mechanism disappears |

No negative conclusion about the whole sentence follows solely from a
blocked atomic denial. In the formal construction the negative root sign
uses the singleton existential and the opening schedule. A core-only
experiment should permit both indeterminacy and reference failure.

Collect separate responses for support, explicit denial, lack of information
and failed reference. Include an oral paraphrase and a continuation asking
which instructor a later pronoun picks out. In a separate group measure
whether original identifiers remain recoverable. Avoid training the main
group to attend to provenance by testing recovery first.

The primary planned contrast is change in explicit rejection after a
true merge versus relabelling, relative to the same difference with
a broken cycle. Analyze all responses with crossed item and participant
effects. Report the four response proportions and planned contrasts with
uncertainty intervals. Report both the randomized comparison and a
separate reading-stratified analysis. Reading choice after treatment
is a potential mediator and is unsuitable as an automatic exclusion.
Determine item count and sample size by simulation after a pilot supplies
variance estimates and after a smallest meaningful contrast is fixed.

If the intervention changes reference failure alone, the signed prediction
has no supporting evidence. If participants retain identities across a
merge, the manipulation has failed. If the three-conjunct paraphrase
reliably receives another scope, the task does not test the sentence
theorem. The cardinality thresholds concern mathematical witnesses and
need not appear as a discontinuity in human response times.

## Reviewer return sheet

Record a verdict and the smallest counterexample or missing derivation
for each independent question.

1. Does the five-row proof rely on more than disjoint upward-persistent
   signs, well-foundedness and two gaps at minimal rows?
2. Is an equivalent result known for inclusion constraints, coloured
   ordered sets, database dependencies or constrained team selection?
3. Is the distinction between the native existential, the published
   world criterion and Joint defensible at each claimed application?
4. Which parts of the fresh history have independent linguistic motivation?
5. Does preserving provenance alter the interpretation in the proposed
   way? What alternative model predicts the same judgments?
6. Do the proof exports and finite controls reproduce from the fork?
7. Does the resource argument assume dense predicates, an implicit domain,
   or access to a non-effective oracle at any point?

An independent semantic review, a Lean reproduction and experimental
validation are three separate outcomes.

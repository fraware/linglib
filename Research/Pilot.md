# Which witnesses matter to speakers?

Pilot protocol, version 1. No participant data, preregistration or ethics approval is implied.
Obtain the applicable institutional determination and consent prior to recruitment.
The materials target adult fluent English users. Record language background and include
a native-English sensitivity analysis. The target construction follows
[Elliott & Sudo (2025), (116)](https://doi.org/10.3765/sp.18.2). The design and
operational choices below are proposed here.

## Assignment and measurement

Generate a new CSV with `python3 Research/experiments.py pilot.csv`.
Randomize individuals in shuffled blocks across 72 study/task/list combinations.
Assign one combination per person. Present its eight trials in position order.
The first six fields are administrative. Show context and record, then probe,
keeping the context available. Give no feedback. Treat names as local to each trial.
Each list uses eight lexical frames once and two trials per condition.
Within a task each frame and serial position occurs twice per condition across lists.
The 576 scheduled presentations include repeated text across lists.

For split, books and might ask “Given the information above, how appropriate would it
be for a careful speaker to say this?” Use 1 (completely inappropriate) through 7
(completely appropriate), with a separate “I could not interpret this sentence” option.
Follow with “Does the information settle whether the statement is true?” and four
choices (settled true, settled false, unsettled, unclear meaning). Keep appropriateness
primary. Treat the second response as exploratory, since these readings need not
align. In reference ask “How natural is the last sentence as a continuation?” on the
same scale with naturalness labels. Then ask “Who asked?” with one member, the
whole group, another group, and unclear as options. Never introduce a name into
the reference context.

Collect one free paraphrase after the block by randomly selecting one critical trial
(0 or 1 for split, 2 for books and might, 0 or 2 for reference). Two coders blind
to hypotheses classify scope of negation, identity of witnesses and whether the
pronoun refers to one or several entities. Record separate codes and disagreements.
Use these for diagnosis, never to exclude a response that challenges a prediction.

## Four diagnostic studies

| Study | Conditions 0 / 1 / 2 / 3 | Principal comparison |
|---|---|---|
| split | All or none across records / one in each role per record / all in both / none in both | Compare 1 minus 0. Both 0 and 1 have two readers across four person-record slots. Only 1 has both roles together. |
| books | One read and covered / two both covered / two one covered / two neither covered | Compare 1 minus 2. Condition 0 calibrates number and 3 checks the lower endpoint. |
| reference | Existential + they / existential + group / negated universal + they / negated universal + group | Compare (0 − 1) − (2 − 3). Compare singular interpretations of 0 versus 2 separately. |
| might | No object / two neither covered / two one covered / two both covered | On the negative task compare 2 minus 3. Check that the positive task rates 2 above 1. |

**Split.** Separate and joint possibility controls use distinct groups. Separate
possibility should permit 0 and 1. Joint possibility should prefer 1. The printed
first-order premise with pooled denial predicts success only on 0 of these two.
The local analysis reverses that ordering. Pure universal coverage permits both.
Conditions 2 and 3 remove one role. Ratings of literal truth alone do not measure
the felicity of a modal gate. Inspect the records for accidental exhaustivity,
exclusive “either”, and specific-object readings of the negated indefinite.

**Books.** Compare target ratings to explicit every-object and at-least-one
paraphrases in separate groups. A drop in 2 relative to 1 aligns with full pair
coverage. If only the pronoun condition declines relative to both controls, assess
singularity and salience. A preference for one prominent object is an alternative
to a weak existential analysis. The item numbering varies across lists.
The strong and weak alternatives are motivated by the multiple-object discussion
in [footnote 21 and example (71)](https://semprag.org/index.php/sp/article/download/sp.18.2/sp.18.2/13607#page=24).

**Reference.** This adapts the concern of footnote 31. Singular they permits
plural construal, hence the interpretation question. A natural plural continuation
provides no evidence that one bound individual is accessible. Explicit “one”
also changes uniqueness and focus. Follow up with “at least one” and an independent
singular-name calibration if the interaction appears. Accommodation and modality
provide alternatives to direct variable accessibility.

**Might.** The out-of-binder conjunction under (61) predicts simultaneous support
in 2. Inside-binder scope and a positive-priority modal predict only positive support
in 2. Under (132) the negative gate fails on a singleton record even in 1, making
that control informative. Separate groups limit demand effects. Group averages
alone never establish joint endorsement by a single individual. An explicit
negative sentence might invite a different scope. The complete record also makes
epistemic hedging pragmatically marked. Use 1 and 3 to calibrate that cost.

## Analysis and decision rules

Plan four participants per list/task cell (288 total, 32 per task) for a diagnostic
pilot. Record consent, completion, missingness and prior participation. Drop
duplicate respondents after their first submission. Exclude incomplete blocks
from the primary participant contrasts, retain all available trials in sensitivity
analyses. Flag unclear interpretations separately. Report every exclusion and
rates by condition. A high unclear rate is evidence about the materials.

Estimate ordinal cumulative-logit models by study with condition, task, their
interaction where applicable and serial position. Include participant and frame
intercepts and slopes for the principal within-person contrast. With sparse cells
fit regularized slopes, then report sensitivity to intercept-only and leave-one-frame-out
fits. Report predicted category probabilities, expected rating contrasts and 95%
intervals. Also tabulate participant condition means and paired differences.
Treat all results as exploratory. For a confirmatory replication freeze the four
primary contrasts, correct the family with Holm and power the actual crossed model
using independent pilot estimates. Keep new lexical frames for replication.

For scale, with independent Gaussian participant contrasts, two-sided 5% tests
and 80% power, the standardized effect thresholds are 0.511 for a one-group
paired contrast (31 degrees of freedom) and 0.711 for two equal groups comparing
contrasts (62 degrees of freedom). Solve for the noncentral t tail probability
outside ±t(.975) with noncentralities d√32 and d√16 respectively. These idealized
thresholds ignore lexical variation, ordinal responses, multiplicity and missingness.
They do not justify a confirmatory sample size.

Revise an item family if more than 15% select unclear, if explicit controls reverse
their intended ordering, or if paraphrases reveal competing readings on over a
quarter of coded trials. These are prospective pilot decisions. Preserve all pilot
data and report the flagged items. Run a fresh sample after revisions.

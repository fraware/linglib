# Proposed review of the study lemma

[Candidate diff](https://github.com/fraware/linglib/compare/b79990d4b4cdd6de671941cdd9b0646d841fc457...c66d17e2bb743728493a3d949e246d4a1532d13f)

## Draft title

Characterize when existential denial projects in Elliott (2023), (23)

## Draft description

The study proves (23b) for states with a uniform assignment domain. The proof uses
a weaker property of the free variable y. If a point in the state has an extension
in the state where y is defined, y must already be defined at the original point.

This change proves that the property is necessary and sufficient for agreement
for every binary relation, assuming a nonempty individual type and fresh x distinct
from y. Necessity follows by choosing the empty relation. Sufficiency uses preservation
of earlier values under Linglib's assignment extension. The existing uniform-domain
theorem retains its statement as a corollary.

This is a characterization of the existing Lean encoding. The quantifier over
relations matters. Agreement for one fixed relation need not imply the property.

## Before submission

* Recheck upstream HEAD and competing changes. Keep this to one study file.
* Review the interpretation of assignment extension in (21) against the paper.
* Run the complete repository workflow on the fork. The local run covered the study
  build, targeted declaration resolution and repository scripts. All 34 study records
  remain unsigned. The three exported roots passed both kernel checks with a Nanoda
  axiom-printing diagnostic.
* Keep the reachability proofs and model comparisons separate pending interest.

# Proposed review of the study lemma

[Candidate diff](https://github.com/fraware/linglib/compare/b79990d4b4cdd6de671941cdd9b0646d841fc457...12663d680f1a5361bbf1520049aabfdb35d8965b)

## Draft title

`feat(Studies/Elliott2023): characterize projection in (23)`

## Draft description

Following [PR 6258](https://github.com/linglib-community/linglib/pull/6258), the study proves (23b) for states with a uniform assignment domain. The proof uses
a weaker property of the free variable y. If a point in the state has an extension
in the state where y is defined, y must already be defined at the original point.

This change proves that the property is necessary and sufficient for agreement
for every binary relation, assuming a nonempty individual type and fresh x distinct
from y. Necessity follows by choosing the empty relation. Sufficiency uses preservation
of earlier values under Linglib's assignment extension. The existing uniform-domain
theorem retains its statement as a corollary.

This is a characterization of the existing Lean encoding. The quantifier over
relations matters. Agreement for one fixed relation need not imply the property.

## Review scope

The candidate changes one study and preserves its five existing headline theorems.
No ledger change or human sign-off is proposed. The exact condition uses the
value-preserving order already listed as a variant in ex-21. Keep the 2025
comparison and any empirical proposals on the research branch.

# Phase X verification record

Run `bash Research/check_x.sh` from the repository root with the pinned
Lean 4.37.1 environment, Mathlib cache, leanexport, leanchecker,
nanoda_bin and Python 3.10 or later. The local sandbox uses cached
dependency paths. Those manifest changes are excluded from the fork.
The replay builds the imported prerequisites and checks the new research
modules in a fresh directory. It does not rebuild every Linglib study.

## Claim ledger

| Module | Roots | Checked result | Remaining boundary |
|---|---:|---|---|
| [Incidence](Incidence.lean) | 10 | Concrete assignment order, strict atomic cells, layout and exact full-team criterion | Private tag names grow with n |
| [Stock](Stock.lean) | 4 | Bijection to Fin n × Bool, comparability, domain order and atomic blocking transport | General interpreter transport outside the family excluded |
| [Support](Support.lean) | 4 | Sharp slot bound and equality for two-level reports | Compiling fresh syntax into reports is a written argument |
| [Witness](Witness.lean) | 4 | Labelled cycle optimum and factor-two upper bound | Applies to one required successor and neutral links |
| [Quotient](Quotient.lean) | 2 | Invariance under surjective two-way edge lifting, exact pruning query | Tree folding and full query translation are written arguments |
| [Miss](Miss.lean) | 5 | Native positive outputs and exact negative selection filter | Nat carrier, initially only x assigned |
| [Selection](Selection.lean) | 3 | Clause clock, satisfiability equivalence on selected tokens and vertex-cover budget | Finite data encoding and reduction costs are written arguments |
| [Prefix](Prefix.lean) | 4 | Correctness of fresh Boolean quantifier prefixes on separated inputs | Requires a correct matrix and novelty |
| [Matrix](Matrix.lean) | 8 | Literal and connective laws and both final comparison gates | Gate instantiation, closed syntax and machine complexity are written arguments |

The final clean replay reported 44 audited roots, 4,911 exported
declarations, Lean kernel acceptance and zero Nanoda type errors. Nanoda
reported one pretty-printing diagnostic for axioms. The export and
per-root audits permit only Classical.choice, Quot.sound and propext.
The kernel tests share the same formal statements. They do not establish
that the statements capture the intended empirical phenomenon.

## Computational checks

| Script | Checks |
|---|---|
| [partial_ix.py](partial_ix.py) | 8,320 subteams across the two tag encodings |
| [qbf_ix.py](qbf_ix.py) | 1,024 small quantified comparisons |
| [dependencies_ix.py](dependencies_ix.py) | 1,024 support comparisons and 63 vertex-cover reductions |
| [sat_x.py](sat_x.py) | 340 signed formula comparisons on all subsets of five structures |
| [reach_x.py](reach_x.py) | 36 histories covering three sizes, two encodings, two disjunctions and three semantic settings |
| [audit_x.py](audit_x.py) | 4,096 labelled graphs, 63 monotone families and 5,050 subsets of sharp support examples |

The first five scripts exercise the shared interpreter. The last uses
independent combinatorial enumeration. Sizes describe coverage of small
instances, with overlapping inputs. The bare reset, before-reset control,
final signs, exact row equality and empty input cases matter as much as
the positive cases. The reachability programs use tables synthesized for
their targets. Independent human semantic review and experimental evidence
are outstanding.

## Questions for a reviewer

1. Does a shared undefined ancestor justify deleting a defined negative
   possibility? Which weaker condition preserves the intended denials?
2. Which accounts admit the reset-and-filter discourse, given the
   distinction between destructive update and introducing a new peg?
3. Does selection by missing producers already have an equivalent fixed
   expression in earlier bilateral systems with local denial?
4. Is there a sharp bound in formula parameters for globally fresh syntax
   after eliminating impossible local report vectors?

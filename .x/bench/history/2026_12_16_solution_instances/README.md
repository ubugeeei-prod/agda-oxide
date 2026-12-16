# Share the weak head of a solution at its own context

[Decision 2290](../../../decisions/2290_solution_instances.md) compares
base (`cd9f28ec7`) with cand (the same tree plus the solution instances).
Both are release builds on the Blacksmith Testbox (32 vCPU Linux, quiet
host) with Cubical f92da774, one job and a fresh process per row. The
hardware instruction counter is not available in that VM, so the table
compares checker steps, wall time and peak RSS. Steps come from a
debug-only line that printed the remaining budget after each top-level
declaration, applied to both builds with `--max-steps 1000000000`.
gp206 is lines 1–206 of `Cubical/Algebra/Group/GroupPath.agda` with the
module renamed, checked with `--include` of its directory, which holds a
copy of `cubical.agda-lib`. [Raw runs](runs.tsv) are in ABBA order and
all four outputs per input are byte-identical.

| Input | Steps | Wall | Peak RSS |
| --- | ---: | ---: | ---: |
| GroupPath | −6.77% | −6.67% | −3.33% |
| gp206 | −6.78% | −5.95% | +1.73% |
| IterativeSets.Sigma | −7.11% | 0.00% | −0.48% |
| IterativeSets.Sum | −7.05% | 0.00% | +2.07% |

GroupPath uses 36,783,156 steps instead of 39,452,813. The 823 accepted
modules of the
[composed record fields](../2026_12_16_composed_record_fields/checked.txt)
list produced byte-identical reports with 32 jobs. Wall time was 373.8 s
for base and 368.3 s for cand, with peak RSS of 36.9 GB and 36.6 GB for
that single process. Univalence, MorphismProperties and
IterativeSets.OrderedPair also matched.

## Steps per declaration in gp206

Each row starts at the first line of a declaration and counts the
steps until the next one finishes. Rows below 300,000 steps
in both builds are omitted. The two rows that dominate are
`uaCompGroupEquiv` (153) and the `coh-coh` helper of `PropTrunc→Group`
(202), whose square composes it with `cong uaGroup`.

| Line | Declaration | Base | Cand |
| ---: | --- | ---: | ---: |
| 18 | `open import Cubical.Displayed.Base` | 1,041,462 | 1,041,462 |
| 95 | `InducedGroupEquiv` | 738,564 | 734,685 |
| 99 | `InducedGroupPath` | 781,018 | 777,094 |
| 127 | `InducedGroupFromPres·` | 701,854 | 701,854 |
| 134 | `InducedGroupEquivFromPres·` | 3,578,357 | 2,877,691 |
| 138 | `InducedGroupPathFromPres·` | 4,980,557 | 4,279,862 |
| 149 | `uaGroupId` | 310,802 | 229,844 |
| 153 | `uaCompGroupEquiv` | 7,620,733 | 7,263,644 |
| 199 | signature of `coh-coh` | 313,537 | 313,537 |
| 202 | `coh-coh` | 7,978,011 | 7,736,623 |
| 194 | clause of `PropTrunc→Group` | 648,582 | 648,582 |

In a profile of `coh-coh` before
[2269](../../../decisions/2269_solution_scope.md), about half of its steps were spent
after the clause body, settling 17 type obligations of implicit
arguments. Each forced a solution such as `refl ∙∙ ΣPathP … ∙∙ refl`
again for 0.24–1.2 million steps before comparing types.

## Seeding from the assignment

A follow-up stored the assigned value as the instance when renaming
kept it whole, measured against `d3a2935ac` on the same Testbox with
one job. GroupPath fell from 33,727,438 to 29,239,187 steps and gp206
from 25,786,906 to 21,086,758. In the 823-module run with 32 jobs,
`Cubical/Categories/Instances/Sets.agda` then failed at 140:15 with a
`PathP` mismatch around a stuck `primTransp`, and the batch stopped
after 88 modules. Requiring an unchanged solved count kept Sets
checking but left GroupPath at 32,531,997 steps. Requiring it without
seeding left GroupPath at 34,199,086. Neither variant is adopted.


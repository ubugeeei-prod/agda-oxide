# Indexing exposed holes in Cubical obligations

[Decision 2251](../../../decisions/2251_rigid_solutions.md) changes the
initial coverage pass. Build `trunk` from c1508b5239b6717fb1ecd433b3231aa5ecb20b44
and `rigid` from that checkout with the new metas_solutions.ml.
Use the pinned OxCaml 5.4.0+ox release profile on an Apple M5 Pro.
Follow the [preceding protocol](../2026_12_16_inspected_applications/README.md)
for the two GroupPath prefixes and the three IterativeSets modules
at Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.

## Same output, default budget

The [raw samples](runs.tsv) are in process order. Each comparison
uses the arithmetic mean of two runs per build. All four runs per
input returned zero with identical stdout. Other builds ran on the
same host. Elapsed times varied substantially.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| gp158 | −13.18% | −6.51% | −12.92% | −6.55% |
| Sigma | +0.29% | +0.09% | +1.37% | +7.46% |
| OrderedPair | −0.15% | −0.63% | −1.46% | −6.51% |
| Sum | 0.00% | +0.29% | −2.98% | −18.63% |

The Relay input in metas_projection_solutions_test.ml needs 13,296
steps before and 9,199 after, searching for the smallest accepted
`--max-steps` with one job. All four evaluation modes agreed.
Agda 2.8.0 accepted the original and rejected each negative control.

## Work remaining

[Single diagnostic runs](limits.tsv) use the default 100 million steps
on the original GroupPath module and 150 million steps on gp206.
Only the new build finishes gp206, with 121 definitions. The two
programs perform different work at exhaustion. Neither row supplies
a new entry for the library coverage ledger.

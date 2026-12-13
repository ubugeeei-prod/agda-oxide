# Pushout flattening and properties

[The face and composition checks](../../../decisions/1043_pushout_flattening.md)
add HITs.Pushout.Flattening (10 definitions) and HITs.Pushout.Properties
(385 definitions) to the [previous 482](../2026_12_13_loop_adjunction/README.md).
The [484 paths](checked.txt) are a lower bound on upstream Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`.
Agda 2.8.0 checked them using the
[importer procedure](../2026_12_13_reflected_set/README.md)
with Checked220 and SHA-256
`b2e129eda7446ed1363855ae1f2b1e9327c84853cf34d4a49e1af061879dc36c`.

To replay the accepted roots, use the absolute path to that checkout
as ROOT, prefix each path in checked.txt with ROOT/ and pass the paths
in file order to `agx check --jobs 8 --diagnostics compact --include ROOT`.
With separate root budgets, 8b472e2c reproduced the previous 482 in
379.02 s with peak RSS 21,040,054,272 bytes. Earlier serial groups
exhausted their shared 100 million steps. Count only completed roots.

## Evaluator checks

Run both new files together with two workers and each of reference,
native, cached and projection evaluation. All four modes returned
identical output. The modes also agreed byte for byte on the 171
pinned Cubical v0.9 successes and 103 agda2hs modules with three
workers per package. No change to the pinned totals.

Agda 2.8.0 with `--double-check` and each evaluator accepted four
reduced examples and rejected eight. The negative cases changed
the mapped side, base or prefix argument, used a dependent field
at the wrong endpoint, specified a disjunction in two ways,
omitted part of the required extent or disagreed on an overlap.

## Mutation checks

In the reconstructed composition, compare the supplied sides with
themselves in one build and the supplied base with itself in a
second build. The new elab test failed with exit 2 in both builds.
The first mutation accepted a constant side in place of a loop.
The second accepted a point in place of the base loop. Restoring
both comparisons passed all 78 elab cases and the interval
differential test.

## Equal-output control

Follow the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
with HITs.FiniteMultiset.Properties and HITs.S2.Base. Both builds
printed 52 and four definitions with identical output. Each row
reports the median across eight measured pairs.

| Build | Wall ms | User ms | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 8b472e2c | 855 | 815 | 96,559,104 | 7,389,505,378 |
| [Broad refresh](broad.csv) | 870 | 830 | 131,915,776 | 7,610,361,035 |
| ee977721 | 850 | 810 | 130,105,344 | 7,423,299,612 |
| [Refresh from the first dependency](pairs.csv) | 860 | 815 | 130,129,920 | 7,429,855,983 |

The first prototype refreshed from the earliest nonidentity slot.
It raised peak RSS by 36.6%. A concurrent optimization to face
readback changed the baseline. On ee977721 the final implementation
increased median wall time by 10 ms, peak RSS by 24 KiB and
instructions by 0.09%. The two pairs of builds have different
baselines.

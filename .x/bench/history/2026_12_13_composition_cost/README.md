# Composition comparison cost

The [restricted rule](../../../decisions/1038_composition_cost.md)
retains [all 18 additions](targets.tsv) since the 459-root result on
Cubical f92da774. Each row gives the input path and agx exit status.
These individual reruns leave the [477-root lower bound](../2026_12_13_recursive_fin/README.md)
unchanged.

## Resource regression

On Darwin arm64, measure the pinned OxCaml development executable with
`/usr/bin/time -lp agx check --jobs 1 --diagnostics compact --include ROOT ROOT/Cubical/Algebra/Group/Abelianization/AbelianizationAsCoeq.agda`.
Use a 70 CPU second safety limit except for the initial a948f9c5 run.

| Build | Wall s | Peak RSS bytes | Outcome |
| --- | ---: | ---: | --- |
| e19e08a6 | 41.62 | 2,632,351,744 | Checker budget exhausted |
| cd2ccdba | 71.75 | 9,376,497,664 | CPU limit |
| e7613308 | 71.73 | 8,082,866,176 | CPU limit |
| a948f9c5 | 189.35 | 13,781,909,504 | Manually stopped |
| Candidate | 44.37 | 2,778,513,408 | Checker budget exhausted |

The candidate restores the resource diagnostic (exit 3). The interrupted
measurements only bound the resources already spent. This module remains
unchecked and contributes nothing to the pass count.

## Equal-output control

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
with HITs.FiniteMultiset.Properties and HITs.S2.Base. Both executables
reported 52 and 4 definitions with byte-identical stdout. Each series has
eight timed pairs after warmup. Medians follow.

| Series | Build | Wall ms | User ms | Peak RSS bytes | Instructions (billions) |
| --- | --- | ---: | ---: | ---: | ---: |
| [Concurrent](pairs.csv) | a948f9c5 | 995 | 940 | 129,892,352 | 7.431 |
| Concurrent | Candidate | 1080 | 1000 | 130,072,576 | 7.433 |
| [Repeat after corpus checks](quiet.csv) | a948f9c5 | 850 | 810 | 129,794,048 | 7.422 |
| Repeat after corpus checks | Candidate | 850 | 810 | 129,966,080 | 7.412 |

The concurrent run took 8.5% longer on the candidate. The repeat had
equal median times. Peak RSS rose by less than 0.2% in both runs.

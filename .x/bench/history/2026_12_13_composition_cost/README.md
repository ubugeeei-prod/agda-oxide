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

## Evaluator checks

At 9ebc9279 repeat the [pinned successes](../2026_12_13_remainder/README.md)
with three workers per batch. Reference, native, cached and projection
printed identical output for all 171 Cubical and 103 agda2hs inputs.
These checks reuse the accepted paths and package arguments from the
[full run](../2026_12_13_package_coverage_014ef8eb/README.md).

Separately run `agx check --jobs 4 --eval-mode MODE --diagnostics compact --include ROOT`
on the following four paths under upstream Cubical f92da774. Each mode
exited successfully and printed the same output for all 191 definitions.

| Path relative to ROOT | Definitions |
| --- | ---: |
| Cubical/HITs/S1/Base.agda | 86 |
| Cubical/HITs/S1/Properties.agda | 10 |
| Cubical/HITs/Susp/Base.agda | 75 |
| Cubical/HITs/Join/Base.agda | 20 |

## Mutation check

Keep the tests at 9ebc9279 and replace only `unify.ml` with its parent
version to reopen composition systems over applied carriers. Rebuild
and run `agda-oxide/semantics/core/unify_test.exe`. The new test
“should compare systems over applied carriers at ordinary spine cost”
reported five steps instead of four and exited with status 2. Restoring
the restriction and rebuilding passed all 180 unification cases.

The [arm64 and x64 verification reports](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49061244988)
each record 4,818 native cases and 138 modules with safe specifications.

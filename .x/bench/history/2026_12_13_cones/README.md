# Cone families and parameterized circle recursion

With the [family and application changes](../../../decisions/1069_cone_families.md),
agx checks all 67 definitions in foundation.cones-over-cospan-diagrams
and all 48 in UF.UA-FunExt on the original sources. Both previously
failed during inference. These failures accounted for 2,335 and 615
first diagnostics in the [previous run](../2026_12_13_truncated_types/projects.md).
Those counts include dependents which can fail elsewhere.

Agda 2.8.0 accepted both with --double-check. Run from scratch copies
of the source roots and descriptors, using --no-default-libraries -i src
for agda-unimath and --no-libraries -i source for TypeTopology.
The two checkers agreed on 46 reduced pair cases (33 positive and
13 negative) and seven map and instance cases (four positive and three
negative). The repository tests include a constructive pair witness,
a nested family, competing instance fields and distinct circle lines.

## Equal-output control

Repeat the [alternating reference check](../2026_12_13_truncated_types/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and HITs.S2.Base with one job.
All [eight measured pairs](pairs.csv) following warmup produced
identical success lines, with 52 and 4 definitions.

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| e4c7f8a8 | 0.930 | 0.885 | 131,072,000 | 7,630,403,812.5 |
| Combined changes | 0.920 | 0.875 | 130,834,432 | 7,605,925,627 |

The elapsed times overlap. Retain the changes for compatibility.

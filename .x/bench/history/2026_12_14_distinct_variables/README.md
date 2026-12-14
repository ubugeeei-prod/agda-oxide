# Distinct generalized arguments

## Paired semantic checks

Compare `563ae137` and the [1253](../../../decisions/1253_distinct_variables.md)
candidate on OxCaml 5.4.0+ox. The candidate source SHA-256 for
`generalization.ml` is
`2620f358a5ae4100ddf95021c2c06cd2578887852360566685bcbd0455076019`.
Agda 2.8.0 with `--double-check` provided the oracle. Reference, native,
projection and cached modes gave the same counts.

| Accepted | Agda | Before | After |
| --- | ---: | ---: | ---: |
| Aliases, repeated names, shared dependencies and irrelevance | 9 | 9 | 9 |
| Distinct written endpoints or arguments | 0 | 9 | 0 |
| Single eta-expandable unit variable | 0 | 1 | 1 |

The positive controls used opened and qualified aliases, repeated
ordinary and function variables, two forms of a shared equality
dependency, two proposition proof arguments and an irrelevant argument.
The negative controls included a wrong substitution endpoint and the
signature `id {B = x ≡ x} ≡ id {B = y ≡ y}` with both orientations,
a module carrier, a polymorphic carrier, natural numbers, levels,
functions and unit. Agda already rejects generalization over the
eta-expandable unit type. That last negative agrees only in verdict.
The single-name unit case shows the remaining gap.

## Equal-output cost

Reuse the 941-line `Equality.agda` input from
[1252](../2026_12_14_endpoint_levels/README.md). Run five alternating
fresh-process pairs at low scheduling priority using
`/usr/bin/time -lp` and
`ag2o check --jobs 1 --diagnostics compact --include ../control ../control/Equality.agda`.
All ten runs checked 320 definitions and emitted one OpenImportPrivate
warning. Standard output and warning bytes matched across all runs.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.14 | 0.18 |
| User seconds | 0.08 | 0.09 |
| Peak RSS bytes | 27,721,728 | 27,672,576 |
| Retired instructions | 648,774,844 | 650,188,183 |

[Raw pairs](pairs.csv) show a wall time regression of 0.04 seconds
and a user time regression of 0.01 seconds. The observed instruction
count rose 0.22%. Concurrent package checks were active throughout the
measurement. The wall times range from 0.09 to 0.33 seconds.

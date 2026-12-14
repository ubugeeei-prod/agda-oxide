# Generalizing a substitution motive

## Paired semantic checks

Compare the ordinary-hole intersection candidate and the same build
with [1252](../../../decisions/1252_endpoint_levels.md). Both used
OxCaml 5.4.0+ox on the same local build products around `7749207f`.
The paired runs used the initial intersection implementation in
`unify.ml` with SHA-256
`a7101f4fa76aef643b9db191465c1594c8e6c746aecd673cb74c3ac20c571d5b`.
With the later protected-scope guard the full fixture also moved
from 948 to 1047.

The controls use the adjacent `EndpointLevel` specification. Each
count in the first two rows holds in reference, cached, native and
projection modes. The oracle used Agda 2.8.0 with `--double-check`.

| Accepted | Agda | Before | After |
| --- | ---: | ---: | ---: |
| Six positive cases | 6 | 0 | 6 |
| Five negative cases | 0 | 0 | 0 |
| 175 motive variants, default evaluator | 3 | 0 | 3 |
| Monomorphic wrong endpoint, preexisting defect | 0 | 1 | 1 |

The positives include the original equality, its reverse, a transparent
declaration, an extra module parameter, an explicit substitution level,
and an explicit equality carrier. The negatives change the last endpoint
to a distinct written variable, change the goal or reverse the motive
under `--without-K`, use reflexivity without eliminating the proof, or
leave the function argument open.

For the motive sweep, add a third generalizable variable `t : A`. Replace
the body of the lambda by `a ≡ b → c ≡ d` using every arrangement of
`x`, `y`, `t`, `z` that mentions `z`. The three accepted tuples are
`(x,z,z,x)`, `(y,z,z,y)` and `(t,z,z,t)`. All other verdicts matched.

## Equal-output cost

Use the first 941 lines of `src/Equality.agda` at
`efb85fca746f2164fd345c0ef3345f0167980d3f` in a scratch source
directory named `control`, together with `Prelude.agda`,
`Logical-equivalence.agda` and the library descriptor with `include: .`.
The prefix SHA-256 is
`49b8becb965af9abc2c003f3248d07fae6b04c748031cca135fab491d115cfee`.
Run five alternating fresh-process pairs at low scheduling priority
with `/usr/bin/time -lp` and
`ag2o check --jobs 1 --diagnostics compact --include control control/Equality.agda`.
Every run checked 320 definitions and emitted one OpenImportPrivate
warning. Standard output and warning bytes matched across all runs.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.10 | 0.10 |
| User seconds | 0.08 | 0.08 |
| Peak RSS bytes | 27,721,728 | 27,705,344 |
| Retired instructions | 649,158,316 | 649,045,783 |

[Raw pairs](pairs.csv) include wall time variation under concurrent
work and a first pair rising from 0.09 to 0.13 seconds. This measures
the cost on surrounding signatures. No speedup is claimed. The failing
full file was excluded from timing.

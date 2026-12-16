# Function eta under a frozen argument

Use macOS arm64, OxCaml 5.4.0+ox, Dune 3.22.2, default profile and
the default checking budgets. Compare `8d89c4b1c` with the
[frozen eta change](../../../decisions/2231_frozen_eta.md) on that base.
Use Graded Type Theory `fbe73619` as `GTT` and standard library
`2a5a0dec` as `STDLIB`. Each process runs the following command.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$GTT" --include "$STDLIB/src" "$@"
```

## Equal-output control

Run `Definition/LogicalRelation/Properties/Kit.agda` as a single root
under the reference evaluator. Both revisions print the same receipt
for 873 definitions. The table gives all samples in execution order.

| Build | Wall s | User s | System s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Baseline | 14.36 | 13.16 | 0.72 | 1,185,824,768 | 122,580,184,137 |
| Candidate | 14.97 | 14.00 | 0.62 | 1,218,347,008 | 122,365,283,565 |
| Candidate | 19.85 | 16.32 | 1.60 | 909,099,008 | 124,071,230,715 |
| Baseline | 23.53 | 18.15 | 1.99 | 879,378,432 | 124,602,160,212 |

Both candidate runs retired fewer instructions. The first took 0.61 s
longer and the second took 3.68 s less. Peak RSS increased by 32,522,240
and 29,720,576 bytes within pairs. A concurrent package run and a
rebuild overlapped these samples. The drift between pairs is large
enough that the timing and memory effects remain uncertain.

## Original failures

On the baseline, separate reference checks stop on unsolved constraints
in `Definition/LogicalRelation/Properties/Quotient.agda` at 292:42 and
`Definition/LogicalRelation/Unary.agda` at 657:40. Pass the two absolute
paths together in that order. The candidate checks 1,389 and 1,811
definitions respectively in every mode. These are successful checks
of formerly failing roots, so the table has no timing comparison with
the baseline.

| Mode | Wall s | User s | System s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reference | 23.84 | 22.32 | 1.00 | 1,822,851,072 | 256,093,771,476 |
| Native | 25.63 | 24.05 | 1.09 | 1,819,918,336 | 256,325,144,391 |
| Cached | 30.87 | 28.23 | 1.71 | 1,778,368,512 | 257,211,074,073 |
| Projection | 51.30 | 38.55 | 5.26 | 1,133,182,976 | 264,859,835,810 |

The same host was shared during the series. Each mode ran only once.

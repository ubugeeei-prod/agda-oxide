# Metavariables after refining a list

Compare the checker at ag2o784 and the same build with only the
[context change](../../../decisions/1207_list_refinement.md) on
Apple M2 Max, macOS, OxCaml 5.4.0+ox. The candidate relinked the
CLI with a replacement context unit compiled with the same flags.
To reproduce, build `dune build -j 2 agda-oxide/bin/agx.exe` before
and after applying the context change.

## Compatibility

Use the TypeTopology db9692d2 checkout as ROOT. Run the following
from its directory with each evaluator at the default limits.

```sh
ag2o check --eval-mode MODE --jobs 1 --diagnostics compact --include source source/MLTT/List.lagda
```

The baseline reference evaluator stopped at 288:47 with an unsolved
implicit argument. The candidate checked all 142 definitions in
reference, native, cached and projection modes. Agda 2.8.0 accepted
the original with the package flags and `--no-default-libraries -i source`.
Adding `--double-check` stopped in the imported `Naturals/Order.lagda`
at 59:37 with unequal sorts before reaching the list clauses.

Agda 2.8.0 with `--double-check --no-libraries` and all four evaluators
accepted the context specification (177 definitions) and the reduced
case (8 definitions), including an explicit use of the length witness.
They rejected both the incorrect result length and an unrelated hidden
argument without a constraint. The integrated native suites passed
10 context and 70 index cases.

## Equal-output comparison

Copy `source/MLTT/List.lagda` to `source/bound.lagda`, rename the
module to `bound` and replace the wildcard vector immediately after
`delete {0}` on lines 288 and 289 with `(xs , p)`. Splitting the pair
explicitly lets both checkers complete. Keep the same package flags.
Run each invocation in a new process from the source directory.

```sh
/usr/bin/time -lp ag2o check --eval-mode reference --jobs 1 --diagnostics compact --include . bound.lagda
```

One warmup pair preceded [eight measured pairs](pairs.csv). Alternate
the order starting with the candidate. Both builds produced identical
output reporting 142 definitions. This comparison measures the cost of
checking an already accepted module with the extra case in scope.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 0.735 | 0.690 | 101,212,160 | 5,821,589,237 |
| Changed | 0.740 | 0.700 | 101,638,144 | 5,825,065,517 |

Median wall time increased by 5 ms, user time by 10 ms, peak RSS by
416 KiB and retired instructions by 0.060%. The timing ranges overlap.

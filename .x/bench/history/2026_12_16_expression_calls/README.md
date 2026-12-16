# Shared calls in the IntMod import graph

[One addition](additions.txt) to the [828 previous roots](../2026_12_16_reduction_bounds/checked.txt)
gives a cumulative lower bound of [829 of 1,257 Cubical modules](checked.txt)
(65.95%). The input is Cubical/Algebra/Group/Instances/IntMod.agda at
f92da774dd687f717fd0db4e095768e1b73c7a8f, SHA-256
e2fef3aff728206b8598947106c05bccc706ab0d496eff0c48d168305f0ada6d.

Agda 2.8.0 accepted this file with `agda --no-default-libraries` in
a private copy. With the [copattern fix](../../../decisions/2273_applied_copatterns.md)
alone, Agda Oxide still exhausted even a 104 million step allowance.
All [four fresh processes](integration.tsv) checked 40 definitions each
at the default 100 million steps with [2274](../../../decisions/2274_expression_calls.md).

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --include . --eval-mode "$MODE" "$FILE"
```

## Equal-output comparison

Use the [GroupPath ABBA protocol](../2026_12_16_group_path/README.md)
on a shared M5 Pro with OxCaml 5.4.0+ox release builds. Compare
`mixed` (425583a0c) with `scoped` (its evaluator plus 2274).
Set `--max-steps 130000000` only for the paired IntMod runs so that
both builds finish. Exclude the extended runs from coverage.

All [24 processes](runs.tsv) exited successfully with byte-identical
reports per input. Percentages compare arithmetic means of two runs
of each build per input.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| IntMod | −6.82% | −8.03% | −3.19% | −2.23% |
| GroupPath | −4.66% | −2.70% | −5.98% | −13.34% |
| gp158 | −7.61% | +3.00% | −8.07% | −7.91% |
| OrderedPair | +0.75% | −0.20% | −1.86% | −8.72% |
| Sigma | +1.39% | +0.77% | +2.19% | +1.34% |
| Sum | +1.53% | +0.43% | +1.31% | +0.35% |

The shorter iterative set inputs all spent more instructions.
The short GroupPath prefix used more memory. Wall times include
contention from concurrent builds and checks.

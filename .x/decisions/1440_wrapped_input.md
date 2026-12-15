# Check an independent input before its wrapped consumer

In `f <$> xs ⊛ ys`, the type of ys supplies the second input of f.
If f matches on the second input, eagerly checking the first operand
can split on a still unknown type. The independent operand scheduler
now waits on a written operator application when the last argument
of its expected type is a function with an unknown explicit domain.
Keep ordinary dependent arguments in order and leave the recorded
application in source order.

For a lifted transitivity proof over Maybe, Agda 2.8.0 --double-check
and all four modes accepted both valid elimination orders. Using the
first equality twice failed. The original
Definition/Typed/Decidable/Internal/Tests.agda now checks 735 definitions,
including the split at 688:9 which followed the [earlier constructor
fix](1438_constructor_result_scope.md).

## Stable output

Use the [reference command](../bench/history/2026_12_15_substitution_conversion/README.md#original-sources)
with the pinned compiler under /usr/bin/time -lp. Graded/Usage/Inversion.agda
reported 1,208 definitions in every run.

| Build | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: |
| 0089f8fc | 2.47 | 419364864 | 18782727765 |
| Delayed | 2.67 | 417611776 | 18829588084 |
| Delayed | 2.64 | 418316288 | 18870116517 |
| 0089f8fc | 2.62 | 418496512 | 18901092149 |

Mean user time rose about 4.3% under shared load. Mean instructions
rose 0.04% and peak RSS fell 0.25%.

# Generalizing the level of a carrier

[Decision 2154](../../../decisions/2154_constrained_carrier_levels.md)

## Cubical Mini

Use `fba95bc9622375fa5920851f13e7492f1adaf36e` with its original
`cubical-mini.agda-lib`. In fresh processes run
`ag2o check --jobs 1 --eval-mode MODE --diagnostics compact --include src src/FILE`.
Both files failed at `Foundations/Sigma/Base.agda:42:18` on `f49c83dc`.
Reference, cached, native and projection passed at `160e34f9`.

| File under src | Definitions |
| --- | ---: |
| Foundations/Sigma/Base.agda | 29 |
| Foundations/Prim/Equiv.agda | 1 |

Agda 2.8.0 accepted both with `agda --no-default-libraries src/FILE`.
Its optional `--double-check` stopped in the original dependency
`Foundations/Prim/Extension.agda:20:27` with `RelevanceMismatch`.

For the [standalone source](../../../../agda-oxide/semantics/elab/constraints/generalized_dependencies_test.ml)
use the test options and a matching module header. Agda 2.8.0 with
`--no-libraries --double-check` and all four modes accepted the projected
carrier and rejected both mutations. The wrong family domain left an
unsolved constraint in Ag2O. Increasing the reported level by one
produced a sort mismatch. Native tests passed 41 generalization,
107 instance, 109 metavariable, 91 datatype and 133 elaborator cases
along with three differential tests.

## Equal results

Use the positive example with `A : Set` instead of `A : Set a`.
Import `Level` and `Setω` from `Agda.Primitive`. Keep the `atType`
instance. At top level outside the instance block repeat the three
lines defining `underlying` 180 times with names `underlying0` through
`underlying179`. The projection can still block the domain equation
but the level of its argument is fixed. Use `module cost_carrier where`.

Both builds used OxCaml 5.4.0+ox and returned the same summary of 549
definitions. Each fresh process ran
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference .tools/cost_carrier.agda`.

| Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| f49c83dc | 0.02 | 0.02 | 22446080 | 211383890 |
| 160e34f9 | 0.02 | 0.02 | 22495232 | 211383032 |
| 160e34f9 | 0.03 | 0.02 | 22495232 | 211474556 |
| f49c83dc | 0.03 | 0.02 | 22429696 | 211220566 |

Both means for wall time were 0.025 s. Mean retired instructions increased
0.060% and mean peak RSS increased 0.256%.

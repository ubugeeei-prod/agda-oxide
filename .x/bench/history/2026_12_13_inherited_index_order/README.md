# Inherited index ordering

[Decision 1008](../../../decisions/1008_inherited_index_order.md)
explains the two ordering changes. With the pinned category and
standard library include roots, the following files now check
independently under the default development evaluator.

| Categories module | Definitions |
| --- | ---: |
| Category.Construction.Properties.Presheaves.CartesianClosed | 589 |
| Category.Construction.Properties.Presheaves.FromCartesianCCC | 654 |
| Category.Instance.Properties.Setoids.CCC | 78 |
| Category.Instance.Properties.Setoids.LCCC | 598 |
| Monad.Graded | 545 |

These are targeted checks. See the [previous package results](../2026_12_13_category_and_primitive_checks/README.md)
for the original rejections and the upstream importer.

## Common control

Use the two modules in [generalization.agda](../../../../agda-oxide/semantics/elab/constraints/generalization.agda).
Create a safe module Control96 without K. Retain the parameters,
relation and variables of Inherited. Repeat the signature and body
of proof 256 times with suffixes 0 through 255. Omit ordered and
computes. At top level import Agda.Builtin.Nat renaming Nat to ℕ.
Use the declarations of LaterIndex through the variable block at
top level. Repeat the signature of test and the body `test = done`
with the same suffixes. No caller supplies hidden arguments, so both
orders give the same output.

On Darwin arm64 run `agx check --diagnostics compact --include .tools/order96 .tools/order96/Control96.agda`
with each development build under `/usr/bin/time -lp`. Alternate
the first build and omit the warm-up pair (round 0). All stdout
pairs match, with 517 definitions. The [eight measured pairs](samples.csv)
give 30 ms and 24,199,168 bytes median maximum RSS for both builds.
One candidate run took 60 ms. The wall clock resolution is 10 ms.
No speedup follows from these measurements.

## Regression checks

Agda 2.8.0 with double checking and all four agx modes checked the
122 definitions of the updated specification. All 29 generalization
cases and the 1,500-case differential passed. Removing the inherited
index sort caused a product mismatch. Retaining that sort but restoring
the earlier forward heap rejected the trailing hidden pattern. Each
compiled mutation failed its own [new test](../../../../agda-oxide/semantics/elab/constraints/generalization_test.ml).

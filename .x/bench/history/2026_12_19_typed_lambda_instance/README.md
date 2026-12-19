# Typed lambdas as instance indices

The [typed lambda change](../../../decisions/2736_typed_lambda_instance.md) moves
`Data.Vec.Inductive.Correspondences.Unary.Any.Computational` past
the instance depth failure at line 24. Its local helper still fails,
so this adds no coverage.

The [ABBA ABBA control](controls.tsv) ran fresh release processes on
`Data.Fin.Computational.Closure` with one worker, compact diagnostics,
the src root, default limits and reference evaluation. Both builds
report 45 definitions. Mean user time was 4.0575 s at b80a48a89
(A) and 4.005 s with the change (B). Peak RSS was 183,484,416 and
182,992,896 bytes respectively. The first sample overlapped other work.
The difference is within run variation.

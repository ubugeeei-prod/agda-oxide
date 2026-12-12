# Let a local path family wait for an interval argument

In Cubical.Experiments.EscardoSIP at 164:55 the domain of the
outer lambda is unknown when the inner family checks `S (x i)`.
Committing to a function type leaves `x i0` stuck. A later use of
`x` in `pathToEquiv` supplies a path with both endpoints.

Reuse the [postponed lambda](0911_path_family_domains.md) when checking
an interval-to-sort family under deferred local types. Require a direct
application of a distinct local with a flexible type to the interval
binder. Inspect parentheses with the usual work budget. Retry with
the saved scope and require all holes and boundaries when due.

A trial without the local restriction accepted a standalone definition
where Agda 2.8.0 reported unsolved metas. It also changed the diagnostic
for a reversed path. Keep the restriction. The final version and Agda
with double checking agree on a local success and five rejections
(two incorrect endpoints, reversal, a hole and the standalone case).
The standalone diagnostics differ. All four evaluators agree.
EscardoSIP checks 45 definitions and Foundations.Function still checks 30.

See the [paired control](../bench/history/2026_12_13_local_interval_arguments/README.md).
Supporting indirect uses of the interval without delaying the record
families needed by pattern splitting remains open.

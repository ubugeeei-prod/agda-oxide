# Calls after projection dispatch

Release A used `1205a707a` and B used the same revision with
[call retention](../../../decisions/2661_retained_projection_calls.md).
Each invocation used one job, compact diagnostics, projection evaluation,
the pinned agda-unimath source root and the default limits.

The [alternating checks](controls.tsv) of
`synthetic-homotopy-theory/descent-data-equivalence-types-over-pushouts.lagda.md`
all reported 28 definitions. Mean user CPU increased from 8.6325 to
8.7550 seconds. Peak resident size fell from 576,389,120 to
533,397,504 bytes. Other checks ran concurrently.

On the [same set quotient source](../2026_12_19_unimath_set_quotients_replay/sources.sha256),
[A exhausted the checking budget and B finished](quotient.tsv) with
60 definitions. Peak resident sizes were 19,045,924,864 and
8,796,717,056 bytes. The failed process ended earlier, so the times
measure different amounts of completed work. The file was already
in the cumulative count.

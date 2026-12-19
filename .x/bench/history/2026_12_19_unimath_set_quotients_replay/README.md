# Replaying the agda-unimath set quotient check

The [per-module sweep](../2026_12_16_per_module_unimath_2/README.md)
recorded `foundation/set-quotients.lagda.md` at `1e8585a07`.
A release build at `95e95bb1a` exhausted the checking budget on
the same tracked source in agda-unimath at
`6ccc9c784201eb7c07f0cdc4eb646d20c5d36817`.

One [standalone process](standalone.txt) used 51.12 user seconds and
15976169472 bytes at peak under concurrent load. Its diagnostic points
to the module start. Checking [five importers](importers.tsv) separately
points to line 293, the `htpy-eq` application in
`is-section-inv-precomp-set-quotient`. All six invocations used
reference evaluation, one job, compact diagnostics, the manifest
include root and default limits. The [input hashes](sources.sha256)
cover the six entrypoints.

These are resource failures. They add no successes and leave the
historical cumulative count unchanged. It remains open which change
first made the module exceed its budget and how much work is repeated
while checking the section proof.

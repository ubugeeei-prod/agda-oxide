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

## Recheck in four modes

At `6f44ec155`, [the quotient](quotient_replay.tsv) and all
[five importers](importers_6f44ec155.tsv) passed in reference, cached
and native modes. Projection mode exhausted its budget on the quotient
and reported the same resource diagnostic at line 353 of
`foundation/fundamental-theorem-of-equivalence-relations.lagda.md`
in each importer. All six entrypoint hashes matched the original run.
This comparison does not identify the first change in reference mode.

After [retaining calls in projection mode](../../../decisions/2661_retained_projection_calls.md),
the quotient passed with 60 definitions in all four modes. The release
build used the production sources in `704f7e33b`. Each check ran alone
in its own process with one job and unchanged limits. Other processes
ran concurrently. The original cumulative ledger already included this
path.

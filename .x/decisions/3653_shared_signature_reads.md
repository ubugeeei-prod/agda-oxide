# Reuse completed reads of reopened signature lambdas

Copied module signatures can reopen a proof at the same depth
inside several members. In Commutes-with-Erased, a diagnostic build
spent more than seven million allocated minor words reading one
member type in a partial application. Multiple other members in
that opening incurred a similar cost.

For unique inference without capture or rewriting, use the existing
rotating overflow table during signature readback. As in cubical
readback, only a completed read at the same depth can be reused.
Reopened lambdas must agree on binder and body identity, up to
eight bare variables and the shared tail. Keep the threshold,
table sizes, probe bounds, call retention and escape fallback.
The test checks actual sharing in a signature and compares let
readback with ordinary readback.

Compare the release versions on Equality's
`src/Modality/Commutes-with-Erased.agda` in reference mode with
one job, the manifest includes, default limits, compact diagnostics
and `OCAMLRUNPARAM=o=25`. Both processes reported 1,980 definitions.
Measurements from `/usr/bin/time -lp` on a shared machine follow.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 81d837f83 | 110.54 | 74.76 | 3745284096 | 716731962511 |
| Changed | 117.99 | 60.10 | 1743273984 | 572175160285 |

Peak RSS fell 53.5% and elapsed time rose 6.7% in this pair.
The 328 focused checks and both Equality tactic roots passed.
The incremental check passed 9,819 tests and 477 specifications.
Can larger imports also fit within their existing budgets?

The control means for user CPU changed by −7.0% and +0.4% on
Substitution and by −1.5% and −1.1% on Function-universe. All
32 outputs agreed within each workload.

See the [control measurements](../bench/history/2026_12_23_shared_signature_reads/README.md).

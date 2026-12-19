# Delay a field passed before its receiver

In Cubical Mini's `Logic.Discreteness` the expected type of `lower`
is a function. Its argument only becomes a known record later.
For plain overloaded projections with no written arguments, delay
selection under one explicit relevant runtime binder when its domain
is flexible. The existing postponed projection checker must select
the receiver's field and check its result in that extended context.

Agda 2.8.0 and the release checker accept both Count and Flag and
reject a plain natural number as receiver. The pinned module checks
all 30 definitions in reference mode. The controls compare this
change in isolation before integrating the concurrent projected
index change. Substitution averaged 47.5 ms more user CPU under load.

See the [control measurements](../bench/history/2026_12_19_overloaded_field_subjects/README.md).

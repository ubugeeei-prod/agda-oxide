# 2969. Compare unchanged projections in partially refined indices

A partially refined record can contain projections of its own
unchanged fields. Expand its eta form only if a field has changed
and every copied projection has the right receiver type and index.
All parameters must be the same earlier rigid variables. Compare
each field using the usual index equations. Keep the original occurs
check for arbitrary calls and crossed projections.

Exclude records without eta, irrelevant or erased fields, constructor
or projection rewrites, and splitting without K. Which further cases
can use typed projection comparison when parameters are computed? See the
[measurements](../bench/history/2026_12_21_partial_record_indices/README.md).

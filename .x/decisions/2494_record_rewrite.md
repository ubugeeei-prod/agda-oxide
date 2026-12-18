# Match eta expansions of record variables during abstraction

In Miller's `singleton-Decreasing`, the equality for `thick-thin`
uses a type variable where the goal rebuilds it from its two fields.
The earlier syntactic comparison missed the rewrite under a call.

Use the last projection to identify a defined record with eta.
Check the complete constructor spine backwards against its field
table, including each projection identity and the common variable.
Charge every step. Compare variables at the current binder depth
and keep negative placeholder indices out of eta matching.
No normalization or unification is needed. Expansions of more
general expressions remain outside this change.

Agda 2.8.0 with `--double-check` and the local checker accept both
directions under a later binder. They reject swapped fields, mixed
receivers and a record without eta. The abstraction, clause and index
suites passed with the dependent with and coverage differentials.
The Miller corpus accepted all 35 files without incomplete checks.

See the [control measurements](../bench/history/2026_12_18_record_rewrite/README.md).

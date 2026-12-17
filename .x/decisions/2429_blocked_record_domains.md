# Delay a record binder on a blocked domain

A function argument to congruence can destructure the result of a
decoder. A later equality proof supplies the index that makes the
decoder reduce to a record. Attempting to project immediately failed
on the blocked application in Examples.Sorting.Core.

Use the existing lambda obligation for an unannotated explicit pattern
when its function domain is blocked on a metavariable. Preserve the
original scope and wait on retry as well. Final forcing still checks
the pattern, body and result. Keep the ordinary inference path for
a bare flexible domain where the constructor itself can infer a record.

Agda 2.8.0 with --double-check and the native regression agree on
the first projection and reject a type in place of a natural number.
The sorting example reaches a further conversion involving bind and
ret and remains outside the coverage count.
See the [control measurements](../bench/history/2026_12_18_blocked_record_domains/README.md).

# Wait for a code before matching on its interpretation

In Equality's More.Examples, the expected extension fixes the
implicit code of a proposition. Its first argument already matches
a pair from the interpretation of that code. Attempting the split
on the blocked interpretation reports an undefined datatype.

Use the existing pattern replay when a meta blocks the first visible
domain. Keep the pattern test, so variable-only clauses can still
provide information. A rigid neutral cannot request this delay.

The reduced example and Agda 2.8.0 with double checking accept the
pair interpretation and reject a split at the unit interpretation.
The pinned file advances from 71 to 215 where another domain is
blocked. The controls isolate this change on `5ca76fafc`.
Mean user CPU fell 6.5% on Substitution and rose 0.7% on
Function-universe under concurrent load.

See the [control measurements](../bench/history/2026_12_20_decoded_pattern_domains/README.md).

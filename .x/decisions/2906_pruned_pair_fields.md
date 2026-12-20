# 2906. Keep pair field parameters until the map becomes a pattern

In Agda Unimath the first equation constrains a map at a composite
argument. Pruning the non-pattern application can drop a parameter
used by a call inside the resulting pair. A later equation on a bare
variable needs that parameter.

Inspect two-field eta record values using signature quotation when
computing the free variables to retain. The existing quotation guards
preserve calls in lossy inference and use ordinary quotation under
capture or rewriting. Leave other constructors unchanged. The later
equation must still type check.

Both Agda 2.8.0 and the release checker accept the consistent map and
reject the contradictory equation and the underdetermined map.
Lint and 1,394 focused cases pass on the combined build.

Which parameter blocks the adjacent identity systems proof? See the
[measurements](../bench/history/2026_12_20_pruned_pair_fields/README.md).

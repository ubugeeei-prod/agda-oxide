# Default a size cluster when every member is due

Equality's M module compares two tails whose result sizes can both be
infinite. A pending signature disabled global defaulting. The solver
returned no rigid bound for the comparison and each endpoint was marked
constrained, so neither received the default for an isolated size.

After solving, allow the existing infinity default for a cluster if
every metavariable belongs to the range being finished. Keep mixed
clusters open when an older signature can still determine their bounds.
Recheck all original comparisons, including those outside the chosen
context, as in [the original spine rule](0645_default_size_metas_in_their_original_contexts.md).

The reduced mutual block leaves the second signature pending while
the first clause requires a pair of sizes with one below the other.
Agda 2.8.0 and the release checker accept that case and reject requiring
a size strictly below an arbitrary parameter. All 35 size cases and
the sized types differential passed. This does not solve the separate
hypothesis failure in Conat.

See the [four modes and controls](../bench/history/2026_12_19_equality_m/README.md).

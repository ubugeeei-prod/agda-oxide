# 2941. Determine an omitted index before a dependent projection

In `ih _ (λ y lt → …) : P zero`, the omitted index determines
the record type of `lt`. Checking the lambda immediately can leave the
overloaded projection unresolved. When the result applies a surrounding
variable directly to that index, retain the ordinary checked underscore
and compare the result before checking the independent lambda.

The reduced example checks at zero. Both Agda with double checking and
ag2o reject its successor variant because the selected projection returns
a natural number instead of the empty type. Lint and 1,432 named cases
passed. Can the same scheduling help with motives hidden behind record
projections? See the
[measurements](../bench/history/2026_12_21_indexed_projection/README.md).

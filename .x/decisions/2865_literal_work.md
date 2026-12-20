# 2865. Bound speculative numeral wall specialization

Computing a permutation can revisit the same stuck numeral
composition many times. The face check is speculative and it
used the full allowance for specializing a universe. Limit it to
256 value visits per literal. The cache still starts after 64
visits. Universe and product sides retain 32768 visits.

Failure to specialize returns no evidence and leaves the original
composition neutral. This may miss reductions on large sides.
Keep the global checking budget unchanged and test the local
failure as well as both numeral results. Are larger sides common
in the remaining computations? See the
[measurements](../bench/history/2026_12_20_cubical_literal_work/README.md).

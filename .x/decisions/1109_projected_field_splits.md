# Project record path endpoints into split field clauses

A function-valued field may match a constructor after the interval.
The compiled helper is stuck on a neutral argument, so it cannot show
that each branch agrees with the projected endpoint. Check the two
projections in the corresponding branch contexts instead.

Keep this extension to a non-coinductive record, multiple clauses
without rewrites or with-scrutinees, an explicit variable or wildcard
prefix through the interval, and a later constructor split in every
clause. Keep the existing single-clause with rule. Other fields retain
the compiled endpoint checks.

The [Colimit replay](../bench/history/2026_12_13_path_helpers/README.md)
covers both Examples and its public import. Agda 2.8.0 with safe double
checking and all four evaluators agree on the reduced example and
five rejections covering both endpoints, the argument passed to a
projection, an adjacent field and a missing branch.

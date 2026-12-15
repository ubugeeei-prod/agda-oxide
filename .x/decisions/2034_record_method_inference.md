# Settle record methods together

Stdlib-classes defines `ℙ = Pred Σ _` inside `SeparationAlgebra`.
The method `emp` supplies the omitted universe through its type and
definition. Reporting an unsolved argument immediately after checking
`ℙ` prevents that inference.

Check the method declarations with the scope's existing deferred
inference mode. Finish the group's metavariables before exporting the
record's methods. An enclosing local inference scope still owns the
constraints that it would have carried past the record.

Pinned Agda 2.8.0 with `--double-check` accepts a record whose later
method determines the earlier predicate universe, including under a
nested module in the record. It rejects the same declaration without the
constraining method, the declaration with conflicting levels and the
same pair in an ordinary parameterized module. See the
[package replay and timing samples](../bench/history/2026_12_15_record_method_inference/README.md).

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

## Compact module copies

The first change enabled deferred local types throughout each record
body. An open on a bound record receiver then took the general
module-copy path and expanded the projection indices.

Request deferred metavariable finalization for methods through the
record scope. The compact module-copy path applies at the open, and
the full method group still settles its metavariables before export.
The existing applied-module suite passes the 3,000-step test and its
one-step failure assertion.

With the fixture extracted as a standalone source file, the minimum
CLI budget is again 810 steps for its 23 definitions. Adding the
constant method `sample : Tree; sample = leaf` to `Wrapper` brings both
the pre-change and repaired builds to 816 steps for 24 definitions.
The first record inference change exhausted 3,000 steps in both cases.

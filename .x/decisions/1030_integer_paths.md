# Check paths in integer arithmetic

Cubical.Data.Int.Properties uses a seven-operand chain of
`_∙∙_∙∙_` in the multiplication proof. For this non-associative
notation only the middle operand can contain another occurrence at
the same precedence. The [first retry](0975_repeated_delimiters.md)
reserved only the last separator. Pair the separators from the outside
in when every part belongs to the same repeated ternary notation.
Count applications as part of the operand, independent of width.
Charge the scan to the original step budget. Keep the general retry
on mixed input.

The mixed-sign branches of the proof use the positive-positive
branch. Its selected clause makes no recursive call in the same
component. For an interval application with no remaining eliminations
in a group without copatterns, reuse the ordinary non-recursive clause
test before recording an edge. Inspect both endpoints, the family,
level and all arguments regardless of the result. This conservative
walk can still reject a call inside an unused argument.

Agda 2.8.0 double-checked the seven-operand example and a path with
a call selecting a non-recursive clause. An unpaired separator and a
call selecting a recursive clause fail in both checkers. See the
[package checks and focused mutations](../bench/history/2026_12_13_integer_paths/README.md).

# Preserving proof heads in nested rewrite clauses

A generated rewrite function can have binders that do not appear in
the exposed patterns. Keep the ordinary reconstruction first. When a
generated telescope is still open, consume exactly the context size
and require the resulting datatype to match the actual goal. Leave
its arguments opaque. A local function field in a parameterized module
also has its checked domain in the current context.

Agda 2.8.0 and the native checker agree on the reduced nested rewrite
and the module example. Numeric.Nat.Divide now checks 19 definitions.
Scanning agda-prelude accepts 120 of 139 files.

See the [control measurements](../bench/history/2026_12_18_rewrite_goal/README.md).

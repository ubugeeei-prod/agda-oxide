# Check a constructor synonym as an action subject

A partially applied pattern synonym can precede the argument that
determines its function type. In Cubical Mini, `no $ ...` uses this
form when constructing a negative decision. For a unique constructor
and a flexible expected type, refine one explicit binder just as for
a lambda and check the expansion against its codomain. Keep the path
boundary checks for known path types and the existing inference rules
when there is no expected type.

The reduced action passes for a natural argument and fails with
`Bool !=< Nat` for a boolean in both Agda 2.8.0 and this checker.
The pinned discreteness check now reaches the overloaded projection
at line 120. Mean substitution user CPU increased by 10 ms.

See the [control measurements](../bench/history/2026_12_19_constructor_synonym_actions/README.md).

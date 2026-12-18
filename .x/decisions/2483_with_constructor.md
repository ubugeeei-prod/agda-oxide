# Resolving overloaded constructors before with-abstraction

An inferred binder can leave an overloaded constructor waiting even
when the equation queue is empty. Its placeholder hides a call to the
scrutinee in the goal. Run the same deferred settlement used for
postponed equations when constructor obligations remain. Leave final
ambiguity and unsolved goals to the declaration checks.

The reduced case uses two constructors named suc. Agda 2.8.0 with
double checking accepts the projected index and rejects its successor.
The native checker now agrees on both. The 18 abstraction cases,
dependent with differential and 32 auxiliary cases pass.
Numeric.Nat.Sqrt checks all 12 definitions.

See the [control measurements](../bench/history/2026_12_18_with_constructor/README.md).

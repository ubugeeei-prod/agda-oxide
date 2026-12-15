# Resolve a qualified operator with an internal hole

The [earlier change](1412_qualified_sections.md) recognized a qualified
first part with an outer hole. In [Untyped.Erased](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Untyped/Erased.agda#L325)
the section instead looks like `t U.[_]₀`. It fixes the left operand.
All name parts appear in one qualified identifier.

Reuse the existing joined-token expansion with a lookup scoped to the
named module. Only admit a complete sequence of name parts in this
case. This prevents a qualified suffix of a longer notation from
closing an unrelated operator. Ordinary names still take precedence,
and all qualified alternatives now share one fixity check. Pattern
parsing continues to disable sections.

[Tests](../../agda-oxide/semantics/elab/notations/operators_test.ml) distinguish
two qualified sections with different closing parts, full names,
an out-of-scope operator and a false equation. A malformed double
underscore is rejected lexically by both checkers. Splitting a qualified
section across several tokens with multiple internal holes is outside
this rule. See the [replay and measurements](../bench/history/2026_12_15_joined_sections/README.md).

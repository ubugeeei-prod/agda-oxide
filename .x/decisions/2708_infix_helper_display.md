# 2708. Display a qualified helper through an infix operator

Functor composition defines a local helper in a named where module.
Its display form shows the helper as the enclosing binary operation.

Resolve both names to local definitions and use the same mixfix
resolver as field displays. Require two distinct display variables and
the same two arguments in order. Register the display edge through
the existing cycle check. Unsupported forms stay undecided under
warning errors.

Agda 2.8.0 accepts the named helper and reports an unused variable
when the right side repeats its first operand. Under warning errors
the checker accepts the former and refuses the latter, and also refuses
an unresolved operator. See the [measurements](../bench/history/2026_12_19_cubical_mini_functors/README.md).

# 2870. Keep predicate arguments in applied module members

Opening IdealSum at a local ring variable exposed the function type
of +iLincl but erased the membership call inside inclusion. Lossy
unification could determine the carrier of the first predicate of
⊆-trans from its projection. Its proof field remained unknown.

For an ordinary explicit member of a parameterized module in lossy
mode, try the same variable substitution as for a hidden member.
The existing argument check requires a closed section prefix, bound
slots and available variables or permitted field projections. Keep
the normal fallback when the telescope cannot be specialized.
The application and both predicate arguments still undergo conversion.

The reduced example now agrees with Agda. A different receiver fails
and omitting the membership helper leaves an ambiguous predicate
in both checkers. Can similar predicate calls survive specialization
when the argument is a constructed record? See the
[measurements](../bench/history/2026_12_20_cubical_zariski_base/README.md).

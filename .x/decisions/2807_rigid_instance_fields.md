# 2807. Function fields of instances split on rigid variables

A macro can solve a field with the projection of an instance whose
definition splits on a variable. In Cubical Mini's Boolean order the
instance provides a proposition proof for either truth value. The
split is stuck when the inline translation inspects the solution.

Extend the [pending method check](2793_local_copattern_macros.md)
to a rigidly blocked global with ordinary applications followed by
one projection. Use its checked signature and the actual arguments
to compute the field type. A function type rules out a saturated
inline record constructor. Require a compiled user function without
rewrite rules, retain the bounded spine check and leave the term
itself unchanged.

Agda 2.8.0 and the native tests agree on both branches of a dependent
method and reject the wrong result. The existing test for a method
returning an inline non-eta record still refuses translation. A separate
probe with a rigid split and a record-valued field remains unsupported
even though Agda accepts it. That case needs a translation of its own.

[Package evidence and control](../bench/history/2026_12_19_cubical_mini_boolean_order/README.md).

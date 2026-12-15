# Reflect the arguments that belong to the caller

[Agda-unimath's precategory solver](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/reflection/precategory-solver.lagda.md#L240-L278)
inspects the reduced type of its hole, normalises the sides of an equality
and builds an application of a lemma from an earlier anonymous module.
Those three steps need distinct information.

1. Weak head reduction can reveal the head of a fully applied datatype.
   Reflect its arguments as opaque values typed by the successive domains
   of the declaration. The macro can request normalisation separately.
   Keep this rule to defined datatypes with no record projections in the
   spine, no rewrite rules, no free section parameters and no restricted
   reduction environment. The existing path rule remains available.
2. A projection such as `Box.pick b` can return a function whose first
   argument is implicit only after substituting the parameters of `Box`.
   For a normal form, recover the projected function type from the
   neutral head and its eliminations. For a written projection, use the
   checked parameter values to instantiate the telescope. Both forms
   still show the record parameters as `unknown`.
3. Sibling anonymous modules share their printed qualifier. Check the
   visible binding of the same global to count the arguments an enclosing
   scope still supplies. Keep the declared count as a bound and disregard
   shadowing bindings. Otherwise quotation drops an explicit argument and
   unquotation inserts a variable from a sibling.

The ordinary elaborator checks the generated application. These changes
do not recover the original syntax of arbitrary evaluated terms. In
particular, a macro that inspects an opaque argument without requesting
its normal form can still receive an unsupported diagnostic.

Agda 2.8.0 with `--double-check --ignore-interfaces --no-libraries`
and all four Ag2O modes agree on each small example and its negative
control. The controls omit a required section argument, expect the
unreduced alias or mark a hidden argument as visible. The earlier
quotation rules accepted the omitted argument and the incorrect
visibility. The regression tests live in
[`quotation_kit_test.ml`](../../agda-oxide/semantics/elab/reflection/quotation_kit_test.ml),
[`quotation_context_test.ml`](../../agda-oxide/semantics/elab/reflection/quotation_context_test.ml)
and [`reflection_declarations_test.ml`](../../agda-oxide/semantics/elab/reflection/reflection_declarations_test.ml).
They establish executable agreement on these examples.

[Package checks and paired measurements](../bench/history/2026_12_16_reflection_sections/README.md)

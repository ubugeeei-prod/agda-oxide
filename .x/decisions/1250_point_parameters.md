# 1250. Transport two independent constructor fields

In Cubical.Experiments.Generic, converting a database twice should
restore every row. At line 45 the equality was stuck on transport
through a list. A row contains nested inductive pairs, including a
date whose two components change places via univalence.

Follow Agda 2.8.0's `compData` and `defineTranspFun`. Extend the
[unary case](1009_unary_transport.md) in
[PointTransport.transport_constructor](../../agda-oxide/semantics/core/eval/eval_point_transport.ml).
A constructor with two relevant, unerased fields can transport them
independently when its first domain is a type parameter and the
second domain is either a type parameter or the same datatype applied
to its original parameters. Preserve the extent on both transports.
Leave dependent fields to the [filler rule](1237_recursive_payload.md)
where it applies.

## Read the telescope before substitution

Use the declared constructor type to identify parameters. The second
field is under one binder, so a direct reference to variable zero
would depend on the first value. Require a positive index and subtract
one. Recover each direct field's universe from that parameter's sort.
For a recursive tail take the universe from the fully applied datatype
telescope. The list constructor needs this information even when its
arrows lack level annotations. Fail closed when the sort is unavailable.

The recursive occurrence must have the same head and each parameter
exactly once in declaration order. Check applications from outside in,
starting at index one in the second domain and two in the result.
Reversing the parameters of a recursive datatype changes the tail
line. [PointParameters.same](../../agda-oxide/semantics/core/eval/eval.agda)
proves that the two accepted spines select identical slots in the
model. The [elaboration tests](../../agda-oxide/semantics/elab/driver/elab_test.ml)
exercise the actual reductions and refusals. Relating the model to
the full evaluator and its quotation of levels remains open.

Keep the existing checks for a defined unindexed datatype and a
saturated, visible point constructor. Leave the new reduction disabled
during operand capture and rewriting. Charge the telescope and
application walks. Count both transports within one nested evaluation
frame and retain the original bound on recursive depth. The next open
case is a nonuniform recursive field whose own parameter order can
be recovered without assuming the result's line.

[Oracle, resource and paired checks](../bench/history/2026_12_14_point_parameters/README.md)

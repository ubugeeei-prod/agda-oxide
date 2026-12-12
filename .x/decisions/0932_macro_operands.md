# Keep the checked arguments of a named tactic

At [3ba9b5af](../bench/history/2026_12_13_package_coverage_3ba9b5af/README.md#the-next-reflection-operation),
642 checks on Cubical f92da774 reached `quoteωTC` in Displayed.Record.
The operation takes one implicit type before its operand. Extend the
[bounded capture window](0646_retain_tc_result_syntax.md) to recognize
that arity in applications and continuations, retaining the rewrite guard.

## Passing a macro argument through the hole application

Evaluating a named tactic stops one argument before its body. Applying
the reflected hole used to create an environment with no record of the
checked operands. Match the source spine with the reversed value spine
and the plain binders of a function ending in a body. Allow a direct
name or a definition whose entire body is that name. Record the syntax
at each fresh environment cell before entering the body. The synthetic
hole has no corresponding source. Other calls still use ordinary
application. The [position proof](0934_forwarded_operand_positions.md)
explains why two equal values can require different syntax.

## Reflecting the checked fields

An inferred index can have a value without recorded syntax. To inspect
a sibling, walk the checked constructor's telescope with the actual
parameters from its result type and the values of the preceding fields.
The reflected parameters remain unknown. Keep an unavailable field as
a typed, opaque term subject to the usual checks when unquoted. This
lets a tactic parse field names and reuse the original term. An attempt
to inspect the opaque field itself still fails. A projection omits the
record parameters, so missing syntax there need not hide its name.

A lambda can retain a withheld term in a slot that a solved metavariable
discards. Require a representable normal form before keeping such a
lambda. Only expose that form when normalisation was requested. For
ordinary operand syntax, contract eta expansions after substituting
recorded arguments, including the [returned lambda](0935_quoted_operand_indices.md#open-differences).

## Evidence and limits

Agda 2.8.0 and all four agx modes checked Displayed.Record (82 definitions)
and reduced cases with equal-valued expressions, a local variable,
a constructor in Setω, a nested constructor with an inferred field type
and an eta expansion. They rejected the wrong field, a changed value on
replay, incompatible types, the expanded lambda pattern and wrong
variable indices. See the [paired control](../bench/history/2026_12_13_macro_operands/README.md).

A general helper can still erase operand syntax. This change does not
retain arguments through arbitrary case splits. Semigroup.Base reaches
a separate limit at line 94, where a `catchTC` branch leaves constraints.

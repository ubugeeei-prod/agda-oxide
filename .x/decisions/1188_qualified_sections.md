# 1188. Preserve the first part of a qualified operator section

In Cubical's `Categories.Displayed.Weaken`, the section
`Dᴰ.Hom[ f ][_,_]` selects a record module applied to a receiver.
The unqualified projection expects the receiver as an additional argument.
The old resolver used the closing delimiter to identify the section.
It could consequently prove a false equality about the intended application
when an unqualified operator had a different definition of the same type.

[Mixfix](../../lib/mixfix/mixfix.ml) keeps the operator's first atom
when collecting the positions of missing operands. The same traversal
handles open outer operands, retains the other arguments in order and
closes each nested argument once. This happens after parsing, so the
candidate set, fixities, ambiguity retries and parser budgets are unchanged.

A joined delimiter recognized through an ordinary operator can also
complete the spelling of a qualified `syntax` declaration.
[Elaboration](../../agda-oxide/semantics/elab/expressions/expression.ml) rejects
a section binder in a direct operand position of such a declaration.
An operand can still be a complete expression containing its own section.
A joined closing token with no matching notation in the ambient scope
can still fail to parse. Recognizing new qualified delimiters remains open.

[Source equalities](../../agda-oxide/semantics/elab/notations/operators.agda) check
one and two open operands for an arbitrary receiver. These exercise
definitional equality, without establishing a refinement proof for the
resolver. See [the oracle results and measurements](../bench/history/2026_12_14_qualified_sections/README.md).

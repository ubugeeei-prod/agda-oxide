# Infer an overloaded local constructor from its uses

In the pinned standard library at `2a5a0dec0`, line 67 of
`Data.Tree.AVL.Indexed.Relation.Unary.Any.Properties.Insert` defines
`l<k<u′ = l<k , [ k<k′ ]ᴿ` without a signature. Multiple constructors share
the name `_,_`. The subsequent call to `insertWith` determines the pair type.
At `0f4954c2`, inferring the binding failed before checking that call.

Keep the existing direct inference path when a unique constructor or the
argument heads decide the choice. For an unresolved application with
operands inside a scope that defers local types, give the result a fresh
type and reuse the same constructor obligation as expected-type checking.
It remembers the lexical context and checks the operands once a use fixes
the datatype. The shared helper excludes custom operand checkers and
instance arguments. Bare names and top-level inference retain their rules.

In `heads_test.ml`, two records have identical field types. The two
bindings select different records through a later local declaration and
a let body. The projections compute to the same variable by reflexivity.
Agda 2.8.0 and agx both reject an unresolved unused pair, a Boolean in a
natural field and two uses demanding different record types.

Agda 2.8.0 accepted all four affected roots in its normal mode.
The extra `--double-check` run passed on Insert but failed on the
parent's dependency `Any.Properties.HeadTail` at line 72 with
`UnequalTerms`. With `agx check --jobs 1`, Insert and its parent
`Any.Properties` now pass with 197 and 47 definitions respectively.
The Map and Sets membership properties progress to the unsolved implicit
argument in `Map.Membership.Propositional.Properties` at 60:51.

[Paired measurements](../bench/history/2026_12_12_local_constructor_inference/README.md)
use a successful control with distinguishable operand types.

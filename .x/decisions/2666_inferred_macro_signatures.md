# Recognize an inferred signature in a macro block

Cubical Mini defines its witness tactic by giving the implementation
another name in a macro block. Agda 2.8.0 accepts this form with
warnings treated as errors. A definition with arguments and no type
signature fails with Syntax.BadMacroDef.

## Decision

For the UselessMacro check, a simple identifier with a right-hand side
can supply an inferred signature. Leave clauses with arguments under
the existing refusal. The ordinary declaration checker infers the type
and calls check_macro_type before it registers a macro.

## Evidence

The trigger tests distinguish a simple definition from an argument
clause and check adjacent blocks separately. The declaration tests
accept a Term → TC ⊤ alias and reject a unit value under -Werror,
as does Agda. The [package replay](../bench/history/2026_12_19_cubical_mini_witness/README.md)
checks the definition of the witness macro. It makes no claim about
running it in arbitrary downstream programs.

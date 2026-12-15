# Bind the reduced head of a rewrite relation

A `BUILTIN REWRITE` argument must have a relation type and produce a
named head after reduction. Issue6011 returned a bound variable when
applied, but Ag2O registered the name from the pragma and accepted the
module. Agda 2.8.0 reports `InvalidBuiltin` at that pragma. Apply the
checked definition to fresh variables, reduce it with the ordinary
evaluator, and store the resulting head. An alias that reduces to a
postulated relation registers that postulate. A stuck named application
retains its name, and the outermost projection supplies its own name.
[Agda's head extraction](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Base.hs#L198)

Bound module contexts use the same pragma guard as the other builtins
that require a closed context. This keeps the recorded rewrite relation
independent of a module's local parameters.

The upstream rejection inventory now includes Issue6011 at line 11,
column 1. Pinned Agda and the Ag2O fixture runner both reject it. Tests
also cover an unnamed head reached through a specialized module, a
hidden argument, alias rewrites, a projected relation, a pending
definition, and a named case split. Both the reference and alternate
evaluators reject Issue6011 and accept the alias rewrite.

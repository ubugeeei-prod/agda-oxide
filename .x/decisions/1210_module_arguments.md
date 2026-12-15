# Resolve closed operators before counting module arguments

The module aliases in agdarsec's Text.Parser and
Text.Parser.Polymorphic supply a level, `[ Position ]`, a type and
a record. Counting raw atoms made this look like six arguments to
a four-parameter module. Agda 2.8.0 uses `parseArguments` in
`Agda.Syntax.Concrete.Operators` with a known head, as exercised by
its test/Succeed/Issue1245.agda.

Use the expression operator grammar on the arguments with an inert
head. Accept only an application whose head remains that exact atom.
An infix parse involving the head is inadmissible. In particular,
Text.Parser.Monad passes a standalone name that can also be part of
an operator. Counting every successful expression parse would
incorrectly report ambiguity. Reject multiple admissible readings
before using the parameter count or expected types to disambiguate.

Keep empty and single-atom applications on their existing path.
Charge a visit per atom on longer applications and preserve the
bounded alternate-reading search and resolver resource failure.
Convert the resolved trees to the ordinary argument representation
so hidden and named arguments keep their visibility. Check the
grouped arity before elaboration and the supplied arity again after
implicit insertion. Reuse the resulting terms for every member.

Agda 2.8.0 with double checking and ag2o agreed on eight reduced
sources. Three accept nested, adjacent and qualified forms, alias
parameters, a named implicit, an opening and a standalone infix part.
Five reject an unmatched delimiter, an infix application consuming
the head, two admissible parses, a wrong type or an extra argument.
The [Agda example](../../agda-oxide/semantics/elab/declarations/applied_modules.agda)
proves a copied member computes at two grouped arguments for all
natural inputs. The executable suite also checks the exact step
boundary. Both Agda and ag2o verified the example.

The [CLI measurements](../bench/history/2026_12_14_module_arguments/README.md)
include two unchanged successes and the four newly accepted inputs.
The full package replay on the combined build accepted all 27
agdarsec roots. Sharing more of the known-head grammar with extended
lambda patterns remains open because their admissible operands differ.

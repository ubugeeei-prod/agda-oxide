# 1616. Name the elaborator's kernel dependencies

The Core module exports Term, Eval, Unify, Rename and Print together. A
reader used to have to inspect that bundle to find even the definition of
an application. Qualify each use by the module that owns it and declare
the corresponding libraries on the consuming Dune stanza. Keep Core as
a compatibility interface for clients outside this checkout.

On 632ed2746 the pinned compiler's lexer found 10,432 qualified uses in
121 elaboration files. I matched identifiers to exports in compiled
interfaces, then checked dependencies with ocamldep and the build.
Constructors such as Term.Print belong to the term representation.
Unify.default_level_arity belongs to the solver. Leave Agda modules in
test inputs alone.

Before integration the CLI and elaborator built, lint and formatting
passed, and 1,718 elaboration cases ran. The [CLI comparison](../bench/history/2026_12_15_elab_imports/README.md)
records both the results and the timing spread. Moving the implementation
directories separately lets us check path changes independently.

# Bind the checked name of an integer type synonym

In agda-unimath at 6ccc9c784201, the integer type is a closed
synonym for a nested coproduct. Agda 2.8.0 checks `INTEGER` at
`Set` and runs `inductiveCheck` on the reduced head. The two
constructor roles have separate builtin declarations. See
[Rules.Builtin](../fixtures/git/agda/src/full/Agda/TypeChecking/Rules/Builtin.hs)
at lines 104–106, 594–612 and 760–770.

For a transparent function name with no module parameters, check its
type against `Set` and force the closed definition. Require a defined
unsealed datatype with two constructors, fully applied to parameters
and indices without projections. Bind the original name. Do not
identify the coproduct constructors with primitive integer operations.
The existing direct datatype and constructor role checks still run
on their respective inputs. Neither a guessed representation nor a
new primitive enters evaluation.

The [pragma tests](../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
cover the nested sum and reject a single constructor, a function
type, a larger sort, an open family, an abstract or postulated name,
an unsolved argument, a duplicate binding and a foreign tag.
[Measurements and coverage](../bench/history/2026_12_14_integer_alias/README.md)
include the original module and the next blocker.

Agda also permits a direct two-constructor type without payloads
and a separately checked positive injection of a parameterized sum.
The processor still rejects these. Can we support the more general
constructor types while keeping primitive evaluation independent of
unverified representation assumptions?

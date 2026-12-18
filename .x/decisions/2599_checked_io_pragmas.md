# Check postulate bindings and placement of NON_TERMINATING

Cubical Mini's System.IO.Base binds two postulates to Haskell
definitions. It seals the recursive interpreter with NON_TERMINATING.
The lexical warning scan stopped at those pragmas before reaching
the checks on declarations.

Use the parsed declaration list to identify a pragma immediately
before a single signature and a clause for that name. Leave group
checking and sealing to Declaration_order. A misplaced pragma still
triggers refusal under warning errors.

Agda 2.8.0 resolves COMPILE targets in ConcreteToAbstract. Its
MAlonzo/Pragmas.hs accepts the HsDefn form for an axiom. Check the
unqualified name of a file-level, relevant, non-erased postulate for
a GHC value binding with nonempty code. Keep the existing safe-mode
prohibition and conservative checks for other kinds. The checker
does not evaluate, compile or validate the foreign language code.

Agda and the regression accept the two pragmas together and reject
a missing target, a trailing NON_TERMINATING and a proof requiring
the sealed function to reduce. The pragmas, warning triggers,
declarations and definitions suites passed.

[Package coverage and controls](../bench/history/2026_12_19_checked_io_pragmas/README.md)

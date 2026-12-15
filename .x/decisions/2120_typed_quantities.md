# Use checked quantities and explicit universes under fatal warnings

## Decision

Without K, a quantity-zero field can refer to an erased parameter in
its type. Check that type at compile time and restore the previous
mode for the next field. Ordinary field types and all uses of projections
keep their original modality checks.

Identify the parsed quantities on typed binders and fields, and the
first constructor and eta directive of each record. A second directive,
an ignored attribute or an as-pattern still has its own position.
Visit signatures and records within modules as well as at file scope.
Under fatal warnings inspect the elaborated type of a generalizable
variable. Explicit levels and universes indexed by a level have a
determined sort, including under renaming. Keep the refusal for
undecided signatures and holes. The upstream generalizer checks for
open sort metas in [Generalize.hs](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Generalize.hs#L336-L350).

## Evidence and limits

For erased fields Agda 2.8.0 and the four evaluators agreed on two
accepts and four rejects, including an escaping projection, a larger
universe and an adjacent runtime field. The record and warning suites
cover duplicate constructors, conflicting eta directives, nested
signatures and unknown sorts. The prelude with explicit imports checks
under fatal warnings, while a useless public import and an unselected
renaming clash still fail.

[Five Cubical Mini roots](../bench/history/2026_12_16_typed_quantities/README.md)
now pass. The next partial pushout in Foundations.Prim.Extension is
excluded. Ordinary Agda 2.8.0 accepts it, but its extra double check
reports a relevance mismatch at 20:27 and Ag2O leaves a hole there.
How can the partial family be inferred without admitting the irrelevant
argument as a relevant occurrence?

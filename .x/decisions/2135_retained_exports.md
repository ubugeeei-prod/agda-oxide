# Decide import clashes from the retained namespace

A renaming without a using list may introduce a collision with an export
that does not appear in the source text. Rejecting all such directives
under fatal warnings also rejected bijective renamings.

Follow Agda 2.8.0's applyImportDirective_ in Syntax.Scope.Base. Compare
each new name against the immutable retained names, and each corresponding
module against the retained modules. Keep ambiguity at lookup and route
the diagnostic through the active warning mode. Explicit module selections
still have a conservative trigger when there is no corresponding check.
The parser also distinguishes a clause ellipsis from a dotted projection.
Mark only the tokens of an actual ellipsis in the clause head.

For datatype instances use the existing checked registration after
constructor types are closed. Hidden parameters do not create explicit
fields. Record instance directives still require independent checks.

For generalizable families, a checked telescope of level variables,
universe-indexed types and variable domains can end at a known universe.
An underscore supplied as its level is different from a missing result
sort. Require the checked core telescope and corresponding written shape.
A bare hole remains undecided under fatal warnings.

[Runs and limitations](../bench/history/2026_12_16_retained_exports/README.md)
include controls for each change. Can the remaining conservative record
directives use the same typed registration?

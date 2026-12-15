# Preserve checked parameter information

## Generalized record indices

For a variable of type `D _`, register open parameters before settling
their constraints. Settling first can eta-expand a record into separate
fields and lose the name requested in a later call such as `T {c} x`.
Keep the instance and scope checks intact. Tests exercise named use,
the resulting type and a changed index. Seven reduced controls agreed
with Agda 2.8.0, four accepted and three rejected. Ten native suites
passed 662 cases including six differential tests.

## Reflected parameter domains

A metaprogram can match an alias at the head of the inferred type of a
module parameter. Its evaluated type may have lost that alias. Remember
the checked annotation together with its environment for a single named
binder when reflected inference is available. Scope the lookup by the
actual context cell and restore the outer list at module exit. Use the
syntax for a bare variable outside clauses and inserted contexts when
normalization is off. Keep inaccessible solved arguments opaque. Exclude
lifted lets, anonymous helpers and projections from the fallback. The
alias witness and an incorrect de Bruijn index agree with Agda.

For external reflection postulates, check the same full operation types
as for embedded declarations. In particular the level slots in bindTC
must match both input and continuation. Retain the catchall flag through
the ordinary macro clause checker. Declaration support does not imply
that every operation executes. Tests still reject unsupported execution
including askReconstructed and solveInstanceConstraints. Agda 2.8.0 and
the checker agreed on valid external declarations and four mutations
of levels, results and arguments.

[Package checks and controls](../bench/history/2026_12_15_parameter_domains/README.md)
record the cost. Open questions include reconstructing implicit syntax
and extending the retained-domain rule to compound parameter patterns.

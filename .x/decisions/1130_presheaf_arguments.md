# Propagate a result through a written implicit argument

In Presheaf.Morphism the final operand of a displayed functor
constructor contains a lambda. Its argument is a path in a projected
hom type. A written implicit argument caused application checking to
visit that lambda before the result had determined the displayed
categories. The neutral projection could not be applied at a point.

When one explicit application containing a lambda follows a written
implicit argument, consume the implicit with ordinary insertion and
resume planning on the remaining operand. This preserves name checks
and insertion of skipped binders. The existing planner decides when
the result can constrain the operand. A missing constraint still
leaves an unsolved argument.

The [nested application test](../../agda-oxide/semantics/elab/expressions/heads_test.ml)
checks the projected family after a skipped binder. Agda 2.8.0 and
Ag2O reject a mismatched endpoint, a natural used as an interval
point and a misspelled argument. The control with a positional hidden
argument also passes. Should the last argument be planned in the same
way after multiple written indices?

See the [source checks and paired runs](../bench/history/2026_12_13_presheaf_maps/README.md).

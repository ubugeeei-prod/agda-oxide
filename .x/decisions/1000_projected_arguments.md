# Inference through record projections

In Cubical.Categories.Instances.Discrete, the congruence and the slice
morphism both left arguments of a projected Hom function unresolved.
A rigid record variable can supply the head of a neutral application.
During the final retry, consult the elaborator's projection table.
Restrict the arguments applied to a known relevant field of an eta
record to the variables available to the family. Stop at the projection.
The record producer can discard its arguments. Keep the earlier pass
without projection information conservative.

In Cubical.Modalities.Lex, the two arguments of a family are the
projections of the same dependent pair. The target uses the whole
pair directly and under a projected call that still awaits clauses.
Carry its identity and constructor in the sparse inverse. Read both
positions at the current binder depth, in declaration order. Keep
scope, occurs, relevance, eta, projection identity and guard checks.
This avoids a second quotation and evaluation of the blocked call.

Agda 2.8.0 double-checked the new WrappedPair laws and agx checked
the specification in safe mode. They exercise reconstruction and
calculation, not native refinement. Agda accepted an importer including
both modules. All four agx modes checked 20 and 59 definitions
respectively. Nine native suites passed. Reversing the fields, skipping
the blocked projection or ignoring field irrelevance each compiled
and failed a separate unification test. The original 166 tests then
passed again. [Paired controls](../bench/history/2026_12_13_projected_arguments/README.md)
include the Stream wall time increase. Can the inverse safely handle
a complete telescope of more than two fields?

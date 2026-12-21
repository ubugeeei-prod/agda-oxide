# Restrict section arguments through a nested relation field

The second component of a dependent pair can constrain the first
component of `(_ ,_)`. In Equality the constraint is a relation
projected through two records from a rigid family at a variable.
The first component is applied to the section variable even though
the expected family lives outside its scope.

Allow restriction only in the arguments of the fully applied outer
family. Require both projections to be known, relevant and unsealed,
and the inner receiver to have just one bare variable argument. Stop
at the projection. Keep the original equation for conversion. An
undetermined component of an ordinary pair still stays unresolved.

Agda 2.8 and the checker accept the reduced congruence proof and
reject its reverse and a proof hole. Direct tests cover a blocked
index, irrelevant inner field, partial family and sealed projection.
The pinned `Erased/Level-2` moves from the section at 700:15 to a
blocked pattern at 772:51. The path remains uncounted.

See the [control measurements](../bench/history/2026_12_21_nested_relation_sections/README.md).

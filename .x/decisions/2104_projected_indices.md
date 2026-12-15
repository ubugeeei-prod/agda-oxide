# Preserve field projections when contracting index functions

TypeTopology's structure identity proof compares two binary operations
as functions under lambdas. The old index solver recognized a bare
function variable applied to the freshly opened arguments. The same
arguments applied to a field left a lambda in the equation, hiding the
field from record refinement.

Consume exactly the fresh arguments in binder order. Keep the variable
and the residual one or two projections for the existing field checks.
Those checks still decide whether the record supports eta, whether the
slot can be refined and whether the replacement fits its dependencies.
Any other elimination, repeated argument or exchanged argument keeps
the original lambda. Erased binders still prevent contraction.

The colocated Agda proof reconstructs the pair with its original tag.
The executable tests reject changing the tag, exchanging or duplicating
arguments, refining a record without eta and deleting a reflexive
equation without K. Agda 2.8.0 and all four Ag2O modes agree on these
outcomes. For the exchanged and duplicate arguments Agda rejects the
body, whereas Ag2O gets stuck at the split. Solving a field from an
arbitrary function expression remains open.

[The original file and a successful control](../bench/history/2026_12_16_projected_indices/README.md)
measure the change. In `UF/SIP-Examples.lagda`, the arguments pass
through a map before application. That equation remains unresolved.

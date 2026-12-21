# 3295. Infer projections preceding a fixed constructor

A single nullary constructor can replace a field of an eta record
at a split. Check the receiver, projections and relevance, but discard
the later fields because their types can depend on the fixed field.
Never reconstruct the receiver itself. Keep the previous behavior for
a neutral refinement.

Use the new inverse only at a retry or for indices born in a local
signature. Before generalization, an equation on a held dependency can
determine a projection. Keep the equation for conversion and exclude
written variables. Can the inferred family of an overloaded constructor
be recovered if the same variable occurs twice in its spine? See the
[measurements](../bench/history/2026_12_21_refined_constructor_fields/README.md).

# Refine projected function types through typed record obligations

When checking a local map, the domain or codomain can still be a
projection of an unsolved record. In TypeTopology's lifting examples
both the lambda and an application in its body can need the function
type before local type checking concludes.

For explicit function refinement in deferred local checking outside
Cubical mode and shadowing, examine at most 32 recent typed obligations,
charging one step each. Match the original flexible head, the record
owner and the field index. Reuse typed eta expansion with its existing
checks for frozen metas, field quantities and dependent field types.
Reread a solved head before retrying ordinary function refinement.
Missing evidence leaves the previous fallback in place.

This avoids settling unrelated obligations at every projected lambda.
Records without eta remain outside this rule. The colocated
`ProjectedMap` specification establishes reconstruction and preservation
of dependent evidence in the model. It does not prove the implementation.

[Verification and costs](../bench/history/2026_12_16_projected_local_functions/README.md)

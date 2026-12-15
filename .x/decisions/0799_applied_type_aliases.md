# Preserve argument dependencies through applied type aliases

At `e191a10f`, replacing the last `ℕ → ℕ` in the signature of
`NonvariantArguments.unused` with `Endo ℕ`, where `Endo A = A → A`,
made agx reject a proof that two blocked calls agree. In the
[negative control](../fixtures/owned/rejected/metas/nonvariant_alias.agda),
agx used that same ignored argument to infer a missing implicit argument
and accepted the module. Agda 2.8.0 accepts the proof and leaves the
implicit argument unsolved at 21:14.

Extend [decision 0785](0785_nonvariant_type_aliases.md) for visible
single-clause aliases with no matches. A parameter can be bound on the
left or by a leading lambda on the right. Each parameter receives a bit
mask describing which original arguments its actual argument mentions.
Pass those masks in de Bruijn order to the body. This also handles
forwarding and reordering parameters without copying their terms or
normalizing the result under binders.

Follow Agda's `dependentPolarity` from the result back to the first
domain. Start with the arguments required by clauses and by the result.
A required argument adds the dependencies of its domain. An unused
argument contributes none. This replaces the array of domains and the
pairwise scan over later arguments. Charge a step per unfolding and
parameter and one depth level per open alias. Sealed, matching, partially
applied or overapplied aliases still require all arguments. The same
fallback applies beyond the existing polarity mask width and when a
variable in head position would require general substitution.

The new proof in [unify.agda](../../agda-oxide/semantics/core/unify/unify.agda)
and the negative control agree with Agda 2.8.0 under all four agx
evaluators. Unit tests exercise parameter order, repeated arguments,
chained lambda aliases, arity mismatches and sealing. The
[paired measurements](../bench/README.md#applied-type-aliases)
include the original proof module and a separate alias workload.

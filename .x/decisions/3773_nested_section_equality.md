# Prove the outer level equation over two arbitrary levels

Agda 2.8.0 checked the nested section specification, but self-checking
at `41d907690` stopped on the second `refl`. Splitting the join witness
would have to refine the projection `outer s` to `i ⊔ j`.

Keep the section, its candidate and the statement of `outer-level`.
Pass the exact and join witnesses to a local lemma. Its first equality
fixes the inner level, and its second fixes an arbitrary outer level.
The last step still relies on idempotence of the level join.

Agda 2.8.0 in safe mode and the reference, cached, native and projection
self-checks accepted all nine definitions with the new proof. The
original split on a projection remains unsupported. This does not
change the conversion rules or any package result.

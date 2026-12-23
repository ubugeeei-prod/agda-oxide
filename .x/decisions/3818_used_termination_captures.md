# Prove independence of the captures used by a body

A solved argument can capture large proofs and discard them when
applied. In the [late field test](3817_late_instance_record_members.md)
the unused capture alone exhausts the clause scan. The selected field
may still contain a call.

In the finite term model, track variable occurrences through both
positions of an application. Prove that an independent body remains
independent after substitution when every capture it uses is independent.
Derive the original whole-environment rule by ignoring the occurrence
witness. This result does not justify skipping a used argument.

Upstream Agda accepted the module with --safe --double-check and the
reference checker accepted all 23 definitions. Applying this to the
executable walk would also require tracking binders, their annotations
and the environment of each closure. The runtime scan is unchanged.

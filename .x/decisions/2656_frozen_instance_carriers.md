# Resume instance collection after generalization

A body can fix the type of a signature's lambda argument after
generalization has finished. Looking for instance fields in a frozen
type variable then prevented search from resuming. Skip the field walk
only for a bare frozen meta whose retained type is a universe.
An unknown or projected carrier can still expose fields later.

Agda 2.8.0 and the revised checker accept the reduced signature
using reflexivity under double negation. Both reject a body of the
wrong type. Cubical Mini's `Logic.Discreteness` advances from the
blocked search at line 31 to a partial pattern synonym at line 100.
Mean user CPU on substitution rose by 12.5 ms and both peak resident
sizes rose by 48 KiB.

See the [control measurements](../bench/history/2026_12_19_frozen_instance_carriers/README.md).

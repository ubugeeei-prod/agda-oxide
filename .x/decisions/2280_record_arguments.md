# 2280. Recover an unknown record from all its fields

In Cubical.Algebra.Group.ZAction line 607, `isPropIsInKer _ _` omits
both groups. In the lemma's result each group appears as a pair of
its carrier and a structure built from the projections of that same
group. Comparing individual fields left the groups unsolved. Giving
the groups explicitly worked.

Before solving a retained argument in a rollback-capable lossy trial,
look for an unsolved metavariable under the first projection. Require
a defined eta record at each constructor and the exact number of
fields in declaration order. At every leaf compare the full projection
path, including each field's identity, and the underlying application.
Prefix notation can retain a call around a projection. Look through
one such call. Only the complete expansion can stand for the unknown
in ordinary unification. Existing scope, occurs, rollback and delayed
constraint checks still apply. Leave capture and rewriting alone.

Limit the first-field search to 64 cells. Stop exploring new fields
after 256 steps. Each leaf uses the existing bounded spine comparison.
Other shapes use the previous comparison, including a record whose
first field is itself expanded. Would supporting that shape help a
real input?

The colocated proof models dependent record eta under a function.
The native tests also check swapped, duplicated and mixed projections,
strict inference, rollback and a conflicting carrier. Agda 2.8.0 and
all four evaluation modes agreed on the reduced prefix and postfix
examples with and without Cubical paths and rejected the carrier
mismatch. See the [measurements](../bench/history/2026_12_16_record_arguments/README.md)
for the remaining default-budget failure.

All 3,059 core, elaboration and upstream fixture cases passed on
73b17dc54 plus this change. The 22 lossy Cubical controls retained
their reports. The proof passed Agda double-check and all four modes.

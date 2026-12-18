# Recover fieldless eta results under a pruned lambda

Equality's Unit≃⊤ needs the unique map into the empty eta record.
Pruning can solve that map to a lambda whose body is a replacement
metavariable. Once the result type is known, the old check only
recognized replacements at the outermost head.

Carry the owning metavariable into the ordinary function body check
and use the [pruned index rule](0965_pruned_units.md) there too.
Require the original birth and a fieldless eta record. Keep frozen
goals and generalized variables separate and compare the canonical
inhabitant by ordinary unification.

Agda 2.8.0 with double checking agrees on the reduced map and rejects
the non-eta record, Boolean field and one-constructor datatype. All
140 metas tests pass. The reference check advances from line 4471
to a hidden argument at 4714. There is no new coverage credit.
Control peak RSS increased by 720896 bytes while mean user CPU
fell by 0.0125 seconds.

See the [control measurements](../bench/history/2026_12_19_pruned_unit_bodies/README.md).

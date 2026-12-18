# Check generalized record level arguments

A record such as `Family (i j : Level) : Set (lsuc (i ⊔ j))` already
specifies its result sort. Generalizing the arguments introduces metas
for earlier declarations, which alone do not indicate an open sort.

Inspect the completed two-parameter record signature and the domains
of both variables in the elaborated telescope. Keep the written syntax
guard. A bare type hole still produces CantGeneralizeOverSorts under
warning errors, as it does in Agda 2.8.0. The reference compiler accepts
the explicit application in the same position.

[Release checks](../bench/history/2026_12_19_record_level_parameters/README.md)
show that Data.Container.Instances.Map now reaches instance search.
The choice of Map evidence remains open.

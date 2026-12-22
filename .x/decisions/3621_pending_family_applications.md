# Recover the sort of a pending family application

After [counting dependent binders](3620_dependent_family_binders.md),
a tactic can apply a proof to a fresh family and inspect the remaining
product. Its domain now has the form `?P x`. The family is still
unknown, but the type of that exact metavariable application is
recorded before the final index.

Split off only the last ordinary argument. Require the original
context and the same checked prefix as the pending obligation. For
an explicit relevant argument, instantiate the family codomain with
the checked index and require a finite universe. Use it when replaying
the opaque domain. The solver must still determine the family.

Agda 2.8.0 with double checking and all four release modes accept a
dependent result that determines both family and index. They reject
the wrong head, a dropped or changed binder and two applications
whose results leave the family ambiguous. Scope changes are unsupported
in ag2o. Both ambiguous applications report unsolved metavariables.

The pinned Propositional example previously stopped at 318:36.
All four
release evaluators now check its 236 definitions. How much of a projected relation can the parametrised tactic see?

See the [control measurements](../bench/history/2026_12_23_pending_family_applications/README.md).

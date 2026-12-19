# 2784. Use a result path when an omitted tactic blocks on evidence

The identity laws for monotone maps use a tactic that quotes an
extensionality instance and blocks on the quoted meta. The application
has no visible operands. The result path determines the carrier and
both endpoints. Before comparing it, many extensionality witnesses
are still possible.

Pass the expected type through trailing hidden argument insertion.
Keep it nullable in the recursion and pair it with the codomain
only for a tactic. If the [explicit block](2765_waiting_instance_quotation.md)
cannot be resolved immediately, try converting the instantiated
result path to the expected path in a transaction. Retry the waiting
instance only on success. The tactic still checks its evidence and the
ordinary application check compares the result again. Inference and
instance candidate tactics receive no expected result.

Agda 2.8.0 and the release checker select the natural number witness
in the reduced test. Both reject a tactic demanding the boolean
witness and a path with the wrong endpoint. For the latter, the
checker still reports withheld reflection after rolling back the
comparison. More general suspension across TC effects remains open.

See the [package check and control](../bench/history/2026_12_19_cubical_mini_order/README.md).

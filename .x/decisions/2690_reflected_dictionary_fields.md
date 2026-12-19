# 2690. Select the worker by the reflected projection

Cubical Mini derives a Show dictionary with a recursive precedence
printer and a convenience wrapper. The list and tree printers call
the first field on a child. The [one-field rule](1906_reflected_dictionaries.md)
failed to see that argument when a second field was present.

Keep the restriction to unguarded reflected instances in a recursive
component. Inspect a fully applied record constructor and recognize each
direct worker independently, charging a step for each field. Only a
projection with the matching owner, slot and binder count can follow a
worker with the unchanged variable prefix. A wrapper, a partial
application or an unprojected call retains its ordinary call edges.

Agda 2.8.0 and the release checker accept the predecessor call through
a second field with a different first field. Both reject the same
worker on a rebuilt successor. The termination, metaprogram, instance
and elaboration suites passed. [Both derived printers](../bench/history/2026_12_19_cubical_mini_recursive_show/README.md)
also passed their equality checks in all four modes. Handwritten
constructor origin remains outside this change.

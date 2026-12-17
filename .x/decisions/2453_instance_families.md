# Keeping instance candidates for open families

When a signature contains two overloaded maps, a record projection can
leave the class argument as a metavariable applied to an index beyond
the variables in the current context. The clause may still determine
that family. Discarding every waiting candidate at generalization lost
the map needed by TypeTopology's functor composition identity law.

Keep ordinary trial behavior for a class argument headed by such an
unfrozen family. Continue checking all candidate equations. Keep nested
search unchanged. Treating all open parameters this way also delayed
level and constructor constraints and failed existing instance tests.

Agda 2.8.0 with double checking and all four evaluation modes accept
the reduced example, reject competing maps and reject an ill-typed
proof. The old build rejected the example. The instance, definition,
expression and unification suites passed 619 cases.

See the [control measurements](../bench/history/2026_12_18_instance_families/README.md).

# Recognize closed solutions of nested pairs

A nested record can exceed the 1,024-node pending check even when
the original solved metavariable has no remaining dependencies.
Repeated settlement then rechecks the same dependent fields.

For ordinary lossy inference, use the existing bounded dependency
walk on the original application when readback requests a retry
for a pair with another pair on the left. This checks the solution,
its captures, and the supplied spine before substitution duplicates
them. Keep the retry on unknown dependencies, including cycles,
and during trials, face checks, rewriting and opaque unfolding.
The initial type check, field adoption and erasure checks still run.
No evidence survives the current settlement.

The four evaluators exercise unresolved captures and arguments,
a cycle, retraction and context changes. At the default step limit
the pinned TypeTopology module `ScottLocalesOfScottDomains`
exhausted the budget on the parent and checked 942 definitions
in every mode after the change. Broader record shapes remain open.

See the [control measurements](../bench/history/2026_12_22_closed_nested_pairs/README.md).

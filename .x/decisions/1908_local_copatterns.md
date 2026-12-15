# 1908. Let later uses constrain local copatterns

In Prelude's Container.Foldable, checking a local field clause immediately
tries to split an unknown carrier. A later dictionary and the enclosing
right-hand side supply that carrier. The earlier checker rejected the split
before those constraints became available.

Use the existing local projection queue when a signature still has open
metavariables. Keep the previous Cubical path condition for closed signatures.
Only a single pending function with matching copatterns, further declarations
and a local retry callback qualifies. Preserve the existing exclusions for
shadowing, compile-time and irrelevant contexts and nested local definitions.
Replay all clauses together with their original scope and field notations.
The ordinary checker still owns coverage, reduction and checking each body.

The regression splits Nat into zero and successor through a local operation.
Agda 2.8.0 and all four evaluators accept the complete example and reject a
missing case, a wrong field value, an incorrect equality and a reference to a
later name. The elaboration test run reported 1,737 named cases. Seven pinned
[Prelude modules](../bench/history/2026_12_15_local_copatterns/README.md)
now check. This leaves other forms of ambiguous local declaration pending.

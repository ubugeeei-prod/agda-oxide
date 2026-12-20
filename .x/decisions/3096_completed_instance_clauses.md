# 3096. Bound the scan of completed instance solutions

A solved instance in a local definition can capture a large environment.
Charging for repeated visits alone exhausted the budget on FullReduction.
Immediate fallback on the first small probe also caused unnecessary
expansion on other projects.

For ordinary instances, share the clause walk counter through the
solutions until reaching its dense charging threshold. Then inspect the
complete solved application and quote it if necessary. Keep checking
original instance terms, discarded arguments and group references.
No partial visit can establish absence of a recursive call. Preserve
the original handling of trusted definitions, cubical paths and lossy
instances.

Can a plain with-scrutinee be inspected without expanding its entire
proof in the importing Canonicity theorem? See the
[measurements](../bench/history/2026_12_21_completed_instance_clauses/README.md).

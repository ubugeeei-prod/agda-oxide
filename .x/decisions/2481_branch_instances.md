# Solving instance constraints inside reflection trials

A reflected application may introduce an instance that blocks its own
comparison. After the ordinary retry, consider only the new prefix of
instance goals from this tactic site and only when the TC interpreter
owns the trials. Keep older obligations separate. Record new witnesses
for termination checking and remove them with the trial's new sorts on
rollback. A failed delayed comparison still prevents the branch from
committing. It must not select a successful fallback.

Agda 2.8.0 and the native checker accept a reflected instance at zero,
reject the successor even with a successful fallback, and allow a nested
successful action to be discarded by its parent. The native diagnostic
for the delayed mismatch remains an unsupported constraint. All 107
macro tests and the differential pass. Numeric.Nat.GCD.Extended now
checks all 31 definitions.

See the [control measurements](../bench/history/2026_12_18_branch_instances/README.md).

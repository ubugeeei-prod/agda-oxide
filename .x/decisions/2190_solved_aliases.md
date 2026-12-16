# Preserve solved aliases in retained-call comparisons

In [lossy conversion](1085_lossy_unification.md) exposing a solved
metavariable can return another flexible head. The second head could
have acquired a solution since the first assignment. Consider
`Triple x true x` against `Triple k k (copy false)`. The first index
identifies `x` with `k` and the second fixes `k` at `true`. Comparing the
third index previously replaced that solution with `copy false`.
This allowed a type error under `--safe --lossy-unification`.

Before attempting to assign a retained call, check that the exposed
metavariable is still unsolved. Otherwise let ordinary conversion
follow the alias and check the actual values. This applies in either
argument order. Preserve the existing scope, occurs and frozen checks
for unsolved heads. The guard adds one constant-time solution lookup
at the assignment site and retains no extra state.

The native regression failed on its expected mismatch before the fix.
It checks both argument orders and the final solution count. A separate
source test exercises the three indices. Agda 2.8.0 and all four Ag2O
evaluators agreed on three accepts and three rejections after the fix.
See the [controls and costs](../bench/history/2026_12_16_solved_aliases/README.md).

## Open problem

The counterexample arose while tracing the coherence square in
Cubical's `GroupPath`. In a private diagnostic run on `21331396` the
first comparison of two retained `Iso.fun` arguments consumed the last
78,991,379 steps of the [concrete probe](../bench/history/2026_12_15_forwarded_paths/README.md).
Comparing copies of lambda code and their live captures got past this
comparison. Another comparison then exhausted the budget under
`uaGroup`. Discard that prototype. A useful shortcut would have to
bound structural work and preserve every necessary solving replay.
The alias fix claims no package gain.

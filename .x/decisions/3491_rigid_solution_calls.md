# 3491. Preserve scoped calls in rigid solutions

The [long application readback](3421_blocked_solution_readback.md)
can unfold calls that ordinary renaming would retain. This changes
the proof terms compared later in UniMath's Cartesian product of
set quotients. Disabling the shortcut restored that check but cost
Equality's Church truncation its step budget.

Keep sharing for a long ordinary application blocked by a meta.
For a rigid head or a function awaiting its clauses, require
adjacent occurrences of the same blocked value in the newest
eight eliminations. The scan forces no operands. Otherwise use the
existing bounded renamer. The check for a repeated value selects
a traversal only. Both traversals still check the whole solution
for scope and occurrences. Cubical readback is unchanged.

Exercise both boundaries of the scan, an open blocker and the
rigid and undefined fallbacks in all four evaluators. Would
sharing within the bounded renamer also help sparse solutions? See the
[measurements](../bench/history/2026_12_22_rigid_solution_calls/README.md).

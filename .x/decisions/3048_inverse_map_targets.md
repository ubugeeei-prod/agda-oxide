# 3048. Use the record target before checking inverse maps

Checking the forward map of an equivalence before its target
is known can specialize an implicitly polymorphic field too
early. When a visible lambda precedes an omitted inverse and
two laws, check that each law uses both maps. Bound the scan
to 512 nodes and require an independent result with the same
eta-record head as the target. Try the result comparison in a
reversible trial. All four arguments and the result still go
through ordinary checking.

Wrong projections, either invalid law, wrong argument hiding,
an incompatible carrier and unsolved holes remain rejected.
Does Integer now check through the same import? See the
[measurements](../bench/history/2026_12_21_inverse_map_targets/README.md).

# 3041. Check universe levels at both endpoints of a section

For a complete declaration with ordinary call inference,
consider a section level only when two endpoints require it.
One endpoint can supply two equations with the same join on
the left. Require matching origins for those two equations,
a different origin for the other endpoint, and check that the
flexible operand agrees with the right hand side before solving.
Replay every required equation in the same reversible trial.

A lone bound, mismatched records, guarded evidence and conflicting
origins cannot supply the missing equality. The adjacent Agda
lemma proves the endpoint implication. A shorter alias context
still fails to match. Can such an alias be safely transported? See the
[measurements](../bench/history/2026_12_21_level_endpoints/README.md).

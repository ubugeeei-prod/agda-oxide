# 3110. Compare retained calls before duplicated stuck arguments

A completed call can duplicate its operands across a rigidly blocked
result. When both retained calls have exposed the same rigid head,
inspect their original spines under the existing opening and replay
conditions. Require completed heads and a stable solution count.
Never assign from an inspected spine. Fall back to comparing the
blocked arguments on a mismatch or a new replay request during solve.

Keep the change for the independent gains in TypeTopology and Agda
Unimath. Can we restrict inspection further to avoid the additional
work in Symmetry? See the
[measurements](../bench/history/2026_12_21_retained_blocked_calls/README.md).

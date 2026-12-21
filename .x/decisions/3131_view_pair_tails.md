# 3131. Keep the tail of a pair after splitting a view

A view can fix two adjacent indices of a nested eta pair to the
same constructor applied to distinct fresh variables. Preserve the
original projection after them as an argument to a fresh metavariable.
Check the receiver, suffix depth, canonical fields and any common
earlier index. Keep a free head or require its constructor arguments
to be determined by bound variables. Retain the original behavior
under rewriting and operand capture.

What does a second equality need when only the middle slot is fixed? See the
[measurements](../bench/history/2026_12_21_view_pair_tails/README.md).

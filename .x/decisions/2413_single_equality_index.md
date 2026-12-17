# Infer a single index before an equality tactic

The [equality planner](2409_equality_macros.md) handles two
underscores after a fixed argument. A result can supply just one
index as well. For `lem-plus-zero-r k _ (follows-from (sym eq))`
the result fixes the second argument before the tactic needs to
inspect its input. Continue planning after the fixed argument when
the next argument is a hole followed by one proof. Retain the
restrictions on the binder and on the expected equality.

A reduced sum lemma with a single missing index passes at zero and
fails at one in Agda 2.8.0 and Ag2O. The 84 metaprogramming cases
and the reflection differential pass. Tactic.Nat.Subtract.By now
reaches quotation of a pattern variable at line 137. Preserving its
reflected syntax is still open.
See the [ByEq comparison](../bench/history/2026_12_17_single_index/README.md).

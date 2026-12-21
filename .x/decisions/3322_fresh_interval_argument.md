# 3322. Prune an interval input forced to be constant

If a metavariable applied to a fresh interval is equal to
the same application at a registered endpoint, the result
cannot depend on that interval. Require distinct bare arguments
in the same order, with no occurrence of the interval in the
prefix. Disallow capture and rewriting. Keep the original checks
on frozen and kept metas and recheck the original equation.
Equal results at the two endpoints alone are insufficient.

Can an equation under additional unused binders establish the
same independence? See the
[measurements](../bench/history/2026_12_21_fresh_interval_argument/README.md).

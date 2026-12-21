# 3333. Check independence under extra interval binders

The interval in an equality between a line and its restriction
can have been introduced before additional function binders.
Permit this only when all shared arguments strictly precede it.
Keep the newest-variable rule for a record argument and leave
the underlying narrowing and equation checks unchanged.

Which other displayed constructions require dependence on
those later binders? See the
[measurements](../bench/history/2026_12_21_bound_interval_argument/README.md).

# 2930. Bound expansion of already evaluated arguments

Unique call inference already bounds the evaluation steps spent on a
reduced result. Repeated references to a shared value can still copy a
large tree without spending evaluation steps. Use the existing 8,192
node limit for the outer identity or direct sparse renaming. Let nested
calls share that limit. On exhaustion restore depth, debit actual
evaluation work and rename every original argument under the same
inverse. Keep the current behavior during capture, rewriting and
cubical evaluation.

The combined build passed lint and 1,480 cases, including escape,
occurrence, nested expansion, operand capture and fuel regressions.
Which remaining late checks repeatedly visit the same solved types? See the
[measurements](../bench/history/2026_12_21_retained_expansion/README.md).

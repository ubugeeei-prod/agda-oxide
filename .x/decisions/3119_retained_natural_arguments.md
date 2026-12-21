# 3119. Match rebuilt small naturals in retained calls

Arithmetic reconstructs natural literals even when the value is
unchanged. Within the charged comparison for retained calls, allow
equal fixed-size natural literals to match across distinct cells.
Leave wide numbers and other literals on their previous paths.
Preserve the depth guard, epoch, arity, order and lookup budget.

Can the memory used by the consumers of Dedekind addition be bounded
further without dropping any of their checks? See the
[measurements](../bench/history/2026_12_21_retained_natural_arguments/README.md).

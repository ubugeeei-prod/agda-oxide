# Carry enclosing arguments through inversion and rewrite

When a local helper inverts a value and then rewrites it, the final
call may use an outer proof indexed by that value. Reuse ordinary
with-branch argument selection at the last inversion group before
the rewrite. Exclude names introduced by its patterns. Only changed
types acquire new parameters through the existing abstraction pass.

Agda 2.8.0 with double checking and the checker accept the matching
index and reject a shifted index and a shadowed proof. The matching
case failed at 523eaaa28. Abstraction, auxiliary, elaboration and
differential tests passed. Together with the partial environment
comparison this advances MLTT.Consequences from line 66 to a separate
unsolved implicit at line 157.

See the [control measurements](../bench/history/2026_12_18_inversion_rewrite_arguments/README.md).

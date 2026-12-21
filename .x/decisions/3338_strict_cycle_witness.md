# 3338. Prove strict descent before closing large call graphs

For 128 to 512 retained calls, try to prove a strict diagonal
for every closed walk directly. Choose one argument per function,
excluding the guard. Require each selected entry to have known
depth zero or usable positive depth. Composition preserves
nonnegative depth and propagates usability on a strict path.
The matrix maximum cannot displace a usable positive candidate
with a non-decrease. A closed walk crossing a strict edge thus
has a usable positive diagonal, for any parenthesization.

Remaining walks are inside strongly connected components of the
zero-depth edges. Try another selection there and require that
no cycle of zero-depth edges remains. This covers products of
the retained matrices, including every idempotent self-call.

Bound widths and heights at 64 and trial work at 131,072 charged
units. A failed or inconclusive trial uses the unchanged closure
and graph. Propagate cancellation and checker resource failures.
Which other large blocks fit the two-stage criterion? See the
[measurements](../bench/history/2026_12_21_strict_cycle_witness/README.md).

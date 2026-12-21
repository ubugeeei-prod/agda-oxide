# Inspect solved clause arguments before materializing their terms

In the finite sequence quotient proof a large source term consumes the
retained clause scan before reaching a solved application. Quoting the
result expands a shared proof even when it cannot call a group member.

Reserve up to four scan lengths for applied values after the retained
syntax allowance runs out. Share this reserve across the clause. The
smaller source scan still limits repeated environment walks. A flexible
head or an inconclusive scan still requires exact quotation. Neither
the reduction budget nor the termination criterion changes.

The regression uses a solved function discarding its argument after a
wide prefix. A later direct call must still be recorded. The pinned
finite sequence quotient now checks in all four modes. Whether smaller
reserves suffice for other large applications remains open.

See the [control measurements](../bench/history/2026_12_21_applied_clause_scan/README.md).

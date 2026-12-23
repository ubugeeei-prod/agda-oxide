# Reuse erasure openings under rebuilt variable prefixes

Two closures can contain identical code and differ only in the allocation
of bare variables at their heads. In a large quantity check, compare up
to 24 of those levels with the readback comparator. Require an identical
tail, the same opening depth and the original stack headroom. The table
still belongs to one traversal of the solution store. No quantity verdict
is cached by this change.

The four evaluators exercise the same capture, a different slot and a
different opening level. A reference replay of Equality's Container with
one job and `OCAMLRUNPARAM=o=25` now exhausts its budget at 456:22
(68.73 seconds of user CPU, 695,205,888 bytes peak RSS). The earlier
[readback replay](3681_alternating_blocked_proofs.md) stopped at 453:13.
Can the outermost repeated arguments also share evaluation?

Keep the interrupted Function-universe repeat in the measurements.
One wall time reached 231.96 seconds while that process used only
1.85 seconds of user CPU. Neighboring baseline CPU times also varied
widely, so that series gives no reliable estimate of elapsed savings.

See the [control measurements](../bench/history/2026_12_23_erasure_variable_prefix/README.md).

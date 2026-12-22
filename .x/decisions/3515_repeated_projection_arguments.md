# 3515. Retain completed arguments under repeated projections

The last proof in HoTT-Intro's chapter on set quotients
applies a projected function. Its receiver is a completed call
blocked on the same projection. Expanding this receiver while
finding free variables duplicated a proof before pruning. A
diagnostic read found the same seven slots in the same order
using 227 steps with completed calls and 3,315,598 with expansion.

Extend [rigid pruning](3353_pruning_completed_arguments.md) in
unique inference outside face and endpoint checks. Require the
same opaque blocker, a completed projection candidate and a
completed receiver call. Check the head of the rigid application
against the first spine elimination. Preserve the call arguments
using the existing scope-checked readback. Extra variables may keep
an argument. No assignment is justified by this test.

The regression uses an image that exceeds the readback depth limit
on expansion. Check all four evaluators and require the ordinary
depth failure when the blocker differs or the call is unfinished.
Can later chapters now fit the existing work and memory budgets? See the
[measurements](../bench/history/2026_12_22_repeated_projection_arguments/README.md).

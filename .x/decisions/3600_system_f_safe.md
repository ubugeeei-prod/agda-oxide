# Count SystemFSafe after checking substitution extension

The [partial application fix](3599_partial_rewrite_blockers.md) lets
the proof use the successor clause without changing the rewrite rule
or its abstract arguments. All four evaluators checked the same 94
definitions both before and after integrating through `e509a7f0e`.
Agda 2.8.0 accepted a fresh export with the manifest include paths.

Add this one root to the [ledger](../bench/history/2026_12_22_system_f_safe/README.md).
The acceptance audit lists no other accepted root pending in Abstract
Binding Trees. Its 24 undetermined files remain in the target. Can
the step-indexed examples complete with a warm library cache?

# Inspect Cubical solutions before constructing syntax

In AbGroup.Base, reading back the same constructor fields for a full
context assignment repeatedly rebuilt large terms. Use the existing
bounded Recent table during identity readback and key each entry by
physical identity and binder level. Check rigid scope and the target
metavariable on the way. On either failure restore depth and let
rename_full decide whether to reject, postpone or discard optional
transport levels. Keep rewriting and operand capture on the old route.

The termination checker needs syntax only when the solved argument
might contain a call. Use the pending-meta traversal with a separate
query to check the same heads as the syntax walk. Any flexible head
requires the regular walk. Definitions predating this group cannot
refer forward to it. Check members and inline definitions from the
group's first identifier onward. Keep ordinary quotation for rewriting
and capture. Reuse a negative result only during this traversal.
When inlining, test whether a parameter is absent before inspecting
the corresponding operand for calls that substitution would drop.

The [measurements](../bench/history/2026_12_13_abgroup_readback/README.md)
cover shared values, controls and the 30-second deadline. Retain the
original structural hashes. Shortening them failed to distinguish deep
levels of the repeated graph in the evaluator tests. No step, depth,
memory or wall limit changed.

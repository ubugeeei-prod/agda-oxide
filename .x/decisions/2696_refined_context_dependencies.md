# 2696. Check refined domains in the whole context

The [normalized context query](2695_normalized_context_domains.md)
could try to evaluate a negative de Bruijn index after a pattern
lambda replaced an earlier variable by a term mentioning a later
one. The problem also occurs in a four-argument proof without any
external libraries.

Read the domain back at full depth before quoting it in the shorter
prefix. A dependency at or after its binder makes that prefix invalid.
Keep the entry and its binder information, withholding the type without
saving any out-of-scope term. Reordering the telescope and translating
indices in both directions remains open.

Agda 2.8.0 and the checker count three live variables after the split
and reject a two-entry match. See the [process control](../bench/history/2026_12_19_refined_context/README.md).

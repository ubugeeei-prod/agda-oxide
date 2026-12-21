# 3300. Avoid evaluating projections unused by a solved family

After checking a record, a metavariable for the family of its
second field can be solved to a constant lambda. In a direct
application to the projected input, inspect at most 4,096 syntax
nodes and charge the scan. If the binder is unused, instantiate the
family without evaluating the projection. Keep the checked application
intact. A dependent or inconclusive scan uses ordinary instantiation.

How often does a larger family still require the fallback? See the
[measurements](../bench/history/2026_12_21_constant_projected_families/README.md).

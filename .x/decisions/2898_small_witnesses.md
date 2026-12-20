# 2898. Preserve small instance solutions in HIR

Keeping every completed instance by name changed the HIR of
opened_fields, ex08_hidden_candidate and ex11_qualified_instances.
The [CI run](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/50635882141)
reported these snapshot mismatches.

Evaluate the chosen witness and retain a name only for a wide
constructor with more than eight fields or a field carrying a unary
constructor around a lambda. These are the shapes that motivated
[the readback change](2897_completed_witnesses.md). Use the ordinary
equation for other results. Keep all snapshot expectations intact.
Can the cost of a readback be predicted from a bounded prefix of
the closure environment? See the
[measurements](../bench/history/2026_12_20_small_witnesses/README.md).

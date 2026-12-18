# Distinguish typed pattern names from attributes

Release A (31ac35f81) and B (the [change](../../../decisions/2633_typed_pattern_at_signs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9800 and 1.0475 seconds
of user CPU. Maximum resident sizes were 201244672 and 201359360
bytes respectively. Other checks ran concurrently.

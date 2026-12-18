# Resolve constructor operands after an equality argument

Release A (ae8c02908) and B (the [change](../../../decisions/2526_equality_constructor_operands.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8625 and 0.8550 seconds
of user CPU. Maximum resident sizes were 198541312 and 198410240
bytes respectively. Other checks ran concurrently.

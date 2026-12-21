# Preserve erasure on constrained operands

Release A (970e1d7e7) and B (the [change](../../../decisions/3383_erased_operand_plan.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2200 and 1.1375 seconds
of user CPU. Maximum resident sizes were 204374016 and 205832192
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7875
and 1.7250 seconds with peak resident sizes of 272662528 and 272629760 bytes.

Mean user CPU decreased on both controls, but the first Substitution
run varied substantially in wall time. Peak RSS increased by 1.39 MiB
on Substitution and fell by 32 KiB on Function-universe. Mean instruction
counts changed by less than 0.2% in each control.

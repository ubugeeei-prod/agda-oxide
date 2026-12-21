# Align omitted positional implicits across projections

Release A (e1fa21673) and B (the [change](../../../decisions/3269_positional_field_implicits.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4900 and 1.4775 seconds
of user CPU. Maximum resident sizes were 201949184 and 202670080
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8125
and 2.8325 seconds with peak resident sizes of 275021824 and 274448384 bytes.

Mean user CPU fell 0.8% on Substitution and rose 0.7% on
Function-universe. Peak RSS changed by less than 1 MiB in either
direction. The wall times include contention with native tests.

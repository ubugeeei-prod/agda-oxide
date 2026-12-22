# Keep the opened field name until reduction

Release A (406e90331) and B (the [change](../../../decisions/3624_opened_field_receivers.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3350 and 1.2875 seconds
of user CPU. Maximum resident sizes were 204849152 and 204570624
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8550
and 2.8950 seconds with peak resident sizes of 286572544 and 286228480 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3025 and 1.2125 seconds
with peak resident sizes of 204619776 and 204963840 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.4325 and 2.6475 seconds
with peak resident sizes of 286949376 and 285687808 bytes.

User CPU changed by -3.6% and -6.9% for Substitution, and by
1.4% and 8.8% for Function-universe. These controls include
other activity on the host and establish no general speedup.

The [reverse order](function_universe_reversed.tsv) still showed a
4.5% user CPU increase for Function-universe (2.3975 to 2.5050 seconds).
All eight outputs matched. Mean retired instruction counts differed
by less than 0.1% in each of the three Function-universe comparisons.
The timing increase remains unexplained.

On Equality's [propositional tactics](propositional.tsv), the two
builds checked the same 236 definitions with their default runtime
settings. Mean user CPU went from 3.9850 to 3.6500 seconds (-8.4%).
Peak RSS went from 483295232 to 483524608 bytes. These eight runs
used the same manifest include paths, evaluation mode and job count.

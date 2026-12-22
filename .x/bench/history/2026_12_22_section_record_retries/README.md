# Retry a record after its section universe settles

Release A (f4aba3762) and B (the [change](../../../decisions/3526_section_record_retries.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4775 and 1.4675 seconds
of user CPU. Maximum resident sizes were 205438976 and 205078528
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2775
and 1.9975 seconds with peak resident sizes of 282656768 and 282312704 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9375 and 0.9225 seconds
with peak resident sizes of 204390400 and 204161024 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7750 and 1.7500 seconds
with peak resident sizes of 280510464 and 280444928 bytes.
The initial Substitution run retired 0.09% more instructions on B.
Timing varied under load. These controls do not establish a speedup.

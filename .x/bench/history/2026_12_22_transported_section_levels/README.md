# Retry solved section levels before comparing transported functions

Release A (a2693a477) and B (the [change](../../../decisions/3539_transported_section_levels.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2600 and 1.1400 seconds
of user CPU. Maximum resident sizes were 204193792 and 204783616
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6250
and 2.6200 seconds with peak resident sizes of 278560768 and 278200320 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1025 and 1.1525 seconds
with peak resident sizes of 204144640 and 204652544 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7925 and 2.0625 seconds
with peak resident sizes of 277561344 and 278134784 bytes.
Both repeats were slower with the change. Substitution rose by 0.0500
seconds and Function-universe by 0.2700 seconds, including a 2.67 second
final sample. A separate diagnostic build and check overlapped this run.

A third comparison overlapped the diagnostic check. Each group
of eight outputs agreed. [Substitution](substitution_repeat.tsv) averaged 0.9525 and 0.9500 seconds
with peak resident sizes of 204013568 and 204308480 bytes.
[Function-universe](function_universe_repeat.tsv) averaged 2.0650 and 2.0525 seconds
with peak resident sizes of 279494656 and 279068672 bytes.
The earlier slowdowns did not repeat. These timings do not establish
a general speedup. The step reduction concerns the transport example.

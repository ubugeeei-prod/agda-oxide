# Keep record patterns in disjoint projection branches

Release A (276f8a36f) and B (the [change](../../../decisions/3266_disjoint_record_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3475 and 1.3550 seconds
of user CPU. Maximum resident sizes were 202948608 and 202604544
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1500
and 2.2325 seconds with peak resident sizes of 273104896 and 273989632 bytes.

The first comparison had variable load. CPU rose 0.6% and 3.8%.
In the [Substitution repeat](substitution_repeat.tsv), mean CPU was
0.9375 and 0.9750 seconds (+4.0%), with peak RSS 201900032 and
202571776 bytes. One B run took 1.08 seconds. The other three
were within the A range. In the [Function-universe repeat](function_universe_repeat.tsv),
means were 1.8125 and 1.7850 seconds (-1.5%) with peaks of
272990208 and 272072704 bytes. All outputs still matched.
Both builds predate the independent forced-index termination change.

# Open checked local signatures under lossy unification

Release A (34cee46f7) and B (the [change](../../../decisions/3529_lossy_local_signatures.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7625 and 1.7750 seconds
of user CPU. Maximum resident sizes were 204406784 and 204439552
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0125
and 3.0425 seconds with peak resident sizes of 281329664 and 280625152 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9000 and 0.9125 seconds
with peak resident sizes of 204193792 and 204357632 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7900 and 1.9250 seconds
with peak resident sizes of 280838144 and 281100288 bytes.
Substitution took 0.0125 s more user CPU in both groups. Function-universe
took 0.0300 s more during the checks and 0.1350 s more on the repeat.
A [third group](function_universe_repeat.tsv) averaged 1.9500 s for
each build, with matching output throughout. Mean instruction counts
differed by less than 0.2% in each comparison. The step reduction in
the local signature example does not establish a general speedup.

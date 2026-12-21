# Match rebuilt small naturals in retained calls

The pinned TypeTopology input `DedekindReals.Addition` exhausted
the step budget before this change. With the new match the four
release evaluators each check 308 definitions. The reference job
took 16.82 s user and 787,054,592 bytes peak RSS. The former failed
run at `bdb0e027f` took 19.12 s user and 644,120,576 bytes. Those
two runs did different work. The extension file hit the external
memory guard and has no success from this trial.

For an equal workload, [two ABBA runs](controls.tsv) compare
`a8ae24771` (A) with the change (B) on `Naturals.Multiplication`.
Each release check used one reference job and compact diagnostics,
with 70 definitions. Mean user time rose from 0.805 to 0.818 s
under load. Peak RSS was 106,725,376 and 106,643,456 bytes.
Lint and 1,565 named cases passed.

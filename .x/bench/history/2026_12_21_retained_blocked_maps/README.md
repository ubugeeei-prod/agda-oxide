# Retain a plain map around a blocked application

The combined release on `ab9ab49ad` plus this change checks all
93 definitions in TypeTopology's Factorial.Law in each mode. The
reference run used 4.29 s user and 269,189,120 bytes peak RSS.
The previous release at `549d14c99` crossed a local 1 GB watchdog.
The factorial index and Fin.ArithmeticViaEquivalence also pass.

[ABBA controls](controls.tsv) compare the pinned release at
`549d14c99` (fe127l) with the retention change alone (fa34b2),
grouped by binary in the table. Both releases check 185 definitions
in DedekindReals.Properties and 141 in Logrel-MLTT's Symmetry.
Mean user time rose from 5.320 to 5.715 s and 25.235 to 26.090 s
respectively under concurrent load. Mean retired instructions rose
by 0.05% and 0.01%. Mean peak RSS changed from 279.13 to 278.38 MB
and 905.29 to 905.49 MB.

Lint and 1,547 named tests passed on the combined build. New cases
cover forcing after the blocker becomes defined, capture, rewriting, endpoints, sealed calls, scope and
occurs failures in sparse renaming, depth and step exhaustion.

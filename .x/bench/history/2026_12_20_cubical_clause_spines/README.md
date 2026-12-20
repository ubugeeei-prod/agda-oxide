# Probe complete applications in large clause scans

The [clause scan](../../../decisions/2886_clause_spines.md) passed the termination,
definitions and declarations suites with 248 named cases and `@lint`.

[Two ABBA sequences](controls.tsv) compared 1242e2f04 (A) and this
change (B) on Cubical f92da774, using release builds, one job,
reference evaluation, compact diagnostics and `--include .`. All eight
runs checked the same 34 definitions of KleinBottle.Properties.
Mean user CPU was 3.275 and 3.000 seconds, with peak RSS of 331,153,408
and 330,317,824 bytes respectively. Other builds ran concurrently.

A separate diagnostic pair included experimental path call retention
and endpoint substitution to reach the final termination scan in
Algebra.Univalence. Probing every prefix exhausted the ordinary
budget in 27.22 user seconds at 2,120,794,112 bytes maximum RSS.
Probing complete applications checked 100 definitions in 27.63 user
seconds at 2,125,365,248 bytes. Both traces logged large reductions.
This entry leaves the coverage ledger unchanged.

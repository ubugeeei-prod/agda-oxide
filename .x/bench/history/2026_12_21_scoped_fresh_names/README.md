# Preserve the section of freshly declared names

The two reduced tests for direct use and type queries passed Agda
2.8.0 with `--double-check` and the release checker. The previous
build rejected both and accepted an invalid explicit reapplication.
The new build and Agda reject the extra argument and a wrong law.
DecEqFast still requires the datatype reduction at line 375.

[Alternating runs](control_9.tsv) compare the build with speculative
index tracking to the same build with fresh name scoping. The
reference evaluator checked Tactic.ReduceDec with one job, compact
diagnostics and the three package roots. Each process checked 35
definitions. Mean user time was 5.895 and 5.840 s and maximum RSS
351,617,024 and 351,584,256 bytes.

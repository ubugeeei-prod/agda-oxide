# Pattern directive separator

[Decision 1901](../../../decisions/1901_pattern_separator.md)

The ordinary pattern synonym branch was checked with a module named
Synonyms importing Agda.Builtin.Nat using (zero), followed by 25,000
lines of the form `pattern aliasN = zero` for N from 0 through 24999.
Run `ag2o check --jobs 1 --diagnostics compact Synonyms.agda` with
the pinned dev compiler. The baseline a66b4b09c and the changed parser
gave identical success output in [eight alternating pairs](samples.csv).
Synonyms do not add checked definitions. Both lossless dumps exhausted
their output budget with the same error. The first 500 synonyms produced
identical 183,583-byte lossless dumps.

Darwin arm64, /usr/bin/time -lp, shared host. Mean instructions were
1.007 and 1.004 billion respectively, including the slower first baseline
launch. The candidate retired more instructions in five pairs. Mean wall
times were 0.130 and 0.114 seconds, with two slower pairs and three ties.
The overlap and timer granularity do not support a speed claim.

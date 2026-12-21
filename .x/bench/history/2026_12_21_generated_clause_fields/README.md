# Replay solved field projections in generated clauses

In [ABBA comparisons](controls.tsv) of `89d70022d` (gc163n)
and this change (rf164n), the reference checker now accepts both
11-definition field projections. Agda 2.8.0 with double checking
also accepts them. Six invalid or stale probes remain rejected.
The wrong result type now reports a type mismatch. Agda rejects
the five ordinary negative cases and reports an internal error
at MetaVars.hs:235 for the rolled back hole.

For the changed telescope both builds report the same rejection
in 0.01 s user per run. The first successful field check took
1.03 s elapsed and the repeat took 0.02 s, both at 0.01 s user.
These tiny inputs measure a correctness change. Lint and 710
named tests including the reflection differential passed.

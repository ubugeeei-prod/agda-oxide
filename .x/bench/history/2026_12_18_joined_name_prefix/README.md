# Recover a longer section starting with a complete name

Release A (257ac81c3) and B (the [change](../../../decisions/2520_joined_name_prefix.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8000 and 0.7925 seconds
of user CPU. Maximum resident sizes were 198918144 and 198541312
bytes respectively. Other checks ran concurrently.

The [first series](first.tsv) averaged 0.8050 and 0.8975 seconds of user
CPU with peaks of 198918144 and 198590464 bytes. The second series above
repeats the comparison after a 1.09 s B run. All sixteen outputs match.
Instruction counts and the second series do not show a repeatable slowdown.

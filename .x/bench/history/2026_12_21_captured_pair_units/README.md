# Infer a unit wrapper after a dependent pair split

Release A (aca3e683a) and B (the [change](../../../decisions/2940_captured_pair_units.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9775 and 0.8325 seconds
of user CPU. Maximum resident sizes were 202555392 and 202080256
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.9825
and 1.7900 seconds with peak resident sizes of 295370752 and 292388864 bytes.

The initial A samples were slow on both controls. Peak RSS and mean
CPU fell in this batch, but the later timings overlap substantially.
These samples do not establish a speedup.

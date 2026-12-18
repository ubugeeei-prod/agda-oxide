# Transport enclosing evidence into a local with branch

Release A (509dde158) and B (the [change](../../../decisions/2512_with_enclosing_evidence.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8025 and 0.8125 seconds
of user CPU. Maximum resident sizes were 198885376 and 198737920
bytes respectively. Other checks ran concurrently.

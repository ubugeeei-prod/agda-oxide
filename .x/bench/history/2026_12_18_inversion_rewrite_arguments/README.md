# Carry enclosing arguments through inversion and rewrite

Release A (523eaaa28) and B (the [change](../../../decisions/2528_inversion_rewrite_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8000 and 0.8000 seconds
of user CPU. Maximum resident sizes were 198262784 and 198311936
bytes respectively. Other checks ran concurrently.

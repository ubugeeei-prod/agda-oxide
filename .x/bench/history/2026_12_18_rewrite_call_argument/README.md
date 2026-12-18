# Transporting a proof in a rewrite body

Release A (68ee28e4d) and B (the [change](../../../decisions/2505_rewrite_call_argument.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8125 and 0.8075 seconds
of user CPU. Maximum resident sizes were 199016448 and 199213056
bytes respectively. The upstream checker ran concurrently.

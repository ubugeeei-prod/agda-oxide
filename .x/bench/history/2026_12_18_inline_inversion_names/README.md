# Scope names per inline inversion

Release A (04af511ad) and B (the [change](../../../decisions/2508_inline_inversion_names.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3475 and 1.3600 seconds
of user CPU. Maximum resident sizes were 199491584 and 199311360
bytes respectively. Other checks ran concurrently.

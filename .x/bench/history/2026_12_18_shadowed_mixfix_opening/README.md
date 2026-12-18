# Retry a shadowed opening at a stranded delimiter

Release A (31cceed3c) and B (the [change](../../../decisions/2506_shadowed_mixfix_opening.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0025 and 0.9825 seconds
of user CPU. Maximum resident sizes were 199999488 and 199262208
bytes respectively. Other checks ran concurrently.

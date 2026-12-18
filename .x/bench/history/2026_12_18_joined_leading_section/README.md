# Start a section at a joined leading hole

Release A (0ba11d780) and B (the [change](../../../decisions/2516_joined_leading_section.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8475 and 0.8950 seconds
of user CPU. Maximum resident sizes were 199458816 and 200327168
bytes respectively. Other checks ran concurrently.

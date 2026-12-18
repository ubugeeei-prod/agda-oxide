# Recognize applied projections in eta prefixes

Release A (11730b6db) and B (the [change](../../../decisions/2568_applied_projection_prefix.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9925 and 1.1025 seconds
of user CPU. Maximum resident sizes were 200310784 and 200835072
bytes respectively. Other checks ran concurrently.

The [same comparison](function_universe.tsv) for Equality's
`src/Function-universe.agda` used the two Equality manifest include
roots and gave identical output. Mean user CPU was 2.3375 and 2.2325
seconds, with peak RSS of 362758144 and 364068864 bytes.

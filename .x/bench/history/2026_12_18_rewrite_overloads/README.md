# Resolve overloaded constructors before rewrite abstraction

Release A (9af850ef0) and B (the [change](../../../decisions/2507_rewrite_overloads.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8450 and 0.8425 seconds
of user CPU. Maximum resident sizes were 199737344 and 199196672
bytes respectively. Other checks ran concurrently.

# Share long blocked applications during solution readback

Release A (60aad403b) and B (the [change](../../../decisions/3421_blocked_solution_readback.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1775 and 1.3475 seconds
of user CPU. Maximum resident sizes were 204374016 and 204357632
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2500
and 2.0875 seconds with peak resident sizes of 281788416 and 280805376 bytes.

The first series showed a 14.4% increase in user CPU on
Substitution during concurrent builds. Repeating the runs after
the native checks, [Substitution](substitution_sequential.tsv)
averaged 0.9650 and 0.9225 seconds, and
[Function-universe](function_universe_sequential.tsv) averaged
1.9425 and 1.8950 seconds. Outputs again matched. The latter
control's peak rose from 282,378,240 to 282,771,456 bytes.
Mean instruction counts for both controls stayed within 0.3%
in each series. The time differences do not establish a speedup.

Equality's Church truncation previously exhausted the module
budget. B completed it in reference mode using 12.42 seconds
of user CPU and a peak resident size of 744,341,504 bytes.

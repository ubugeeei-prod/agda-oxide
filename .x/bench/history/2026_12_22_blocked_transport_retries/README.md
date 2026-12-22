# Bound retries for blocked transports paired with points or results

Release A (cc1337859) and B (the [change](../../../decisions/3568_blocked_transport_retries.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7300 and 1.6775 seconds
of user CPU. Maximum resident sizes were 204308480 and 204390400
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0525
and 3.0800 seconds with peak resident sizes of 278282240 and 279166976 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5300 and 1.5150 seconds
with peak resident sizes of 204390400 and 204374016 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9700 and 2.9500 seconds
with peak resident sizes of 278233088 and 277872640 bytes.

Mean user CPU for Substitution fell by 3.0% and 1.0%. For
Function-universe it rose by 0.9% before falling by 0.7% in the
repeat. Peak residency rose by up to 884736 bytes in the first
comparisons and fell slightly on the repeats. Shared machine load
makes the small differences hard to interpret.

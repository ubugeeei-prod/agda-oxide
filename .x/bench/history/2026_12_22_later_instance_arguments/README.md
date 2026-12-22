# Reserve a scan for later instance arguments

Release A (41c311222) and B (the [change](../../../decisions/3589_later_instance_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7075 and 1.6750 seconds
of user CPU. Maximum resident sizes were 203948032 and 204390400
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.1400
and 3.1575 seconds with peak resident sizes of 278577152 and 278593536 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6575 and 1.6775 seconds
with peak resident sizes of 203948032 and 204177408 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0200 and 2.9875 seconds
with peak resident sizes of 278822912 and 278642688 bytes.

Mean user CPU for Substitution fell by 1.90% and rose by 1.21% on
repeat. Function-universe rose by 0.56% and fell by 1.08%. Mean
retired instructions changed by less than 0.25%. Shared machine
timings do not establish a speedup.

In Circle.Induction, a 65,536-node diagnostic probe on a later
solution ran out. An instance scan proved the same solution independent
of the group in 953 charged steps. This only removes one expansion.
A monitor stopped the release reference run after 91.76 s of user CPU
at 2,216,181,760 bytes peak RSS. The previous release was also stopped,
at 2,336,882,688 bytes. Different stopping points prevent a performance
comparison. Neither is a coverage result.

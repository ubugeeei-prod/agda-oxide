# Compare copied closure bodies in retained call arguments

Release A (17beb7b51) and B (the [change](../../../decisions/3574_copied_call_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5700 and 1.5600 seconds
of user CPU. Maximum resident sizes were 204554240 and 204079104
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8950
and 2.9100 seconds with peak resident sizes of 278839296 and 278872064 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5475 and 1.5450 seconds
with peak resident sizes of 204374016 and 204029952 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8525 and 2.7950 seconds
with peak resident sizes of 280674304 and 278740992 bytes.

Substitution used 0.6% and 0.2% less user CPU. Function-universe
used 0.5% more CPU during the check and 2.0% less on the repeat.
Its first peak rose by 32,768 bytes. All other peaks fell slightly.
Other processes shared the machine in both sets. These small changes
give no evidence of a general speedup.

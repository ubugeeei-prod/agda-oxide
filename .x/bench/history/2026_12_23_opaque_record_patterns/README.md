# Check local record patterns before leaving their opaque block

Release A (95f00b69f) and B (the [change](../../../decisions/3637_opaque_record_patterns.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6525 and 1.6250 seconds
of user CPU. Maximum resident sizes were 204750848 and 205094912
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0700
and 3.1075 seconds with peak resident sizes of 286736384 and 286588928 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5950 and 1.6000 seconds
with peak resident sizes of 205471744 and 205193216 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0175 and 2.9825 seconds
with peak resident sizes of 287014912 and 287096832 bytes.

User CPU changed by -1.7% and 0.3% for Substitution, and by
1.2% and -1.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.

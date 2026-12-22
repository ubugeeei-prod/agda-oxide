# Stop at an unknown family before splitting a local record

Release A (11336d6fc) and B (the [change](../../../decisions/3530_nested_record_family_read.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6300 and 1.6650 seconds
of user CPU. Maximum resident sizes were 204767232 and 204374016
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9800
and 2.8925 seconds with peak resident sizes of 280592384 and 281690112 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1600 and 1.2100 seconds
with peak resident sizes of 204455936 and 204341248 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.8400 and 1.8725 seconds
with peak resident sizes of 281100288 and 280395776 bytes.
Substitution took 0.0350 s more user CPU initially and 0.0500 s more on
the repeat. Function-universe took 0.0875 s less initially and 0.0325 s
more on the repeat. Peak RSS on its first comparison grew by 1,097,728
bytes. Mean instruction counts stayed within 0.2% in all comparisons.
These controls show no consistent speedup.

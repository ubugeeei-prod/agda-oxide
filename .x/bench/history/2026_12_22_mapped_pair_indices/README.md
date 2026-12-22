# Retain bundle applications in mapped pair indices

Release A (af9ffa1cc) and B (the [change](../../../decisions/3522_mapped_pair_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8925 and 0.8975 seconds
of user CPU. Maximum resident sizes were 204095488 and 204111872
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.6850
and 1.6975 seconds with peak resident sizes of 280133632 and 280739840 bytes.

Both CPU means rose slightly (+0.0050 and +0.0125 seconds). The
peak RSS increases were 16,384 and 606,208 bytes. Mean instruction
counts changed by -0.17% and +0.02%. No speedup is claimed.

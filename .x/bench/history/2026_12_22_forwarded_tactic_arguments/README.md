# Keep checked arguments when a tactic calls a quotation helper

Release A (68de7e771) and B (the [change](../../../decisions/3511_forwarded_tactic_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4750 and 1.3950 seconds
of user CPU. Maximum resident sizes were 204341248 and 205078528
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8775
and 1.9600 seconds with peak resident sizes of 280395776 and 278970368 bytes.

After the native check, the [Substitution repeat](substitution_sequential.tsv)
averaged 1.0550 and 1.0750 seconds of user CPU, and the
[Function-universe repeat](function_universe_sequential.tsv) averaged
1.7025 and 1.6975 seconds. Each repeat produced eight matching outputs.

For a macro workload the [same order](extra.tsv) checked
standard-library-meta's `Tactic/Extra.agda` with its manifest roots.
All eight outputs agreed at 81 definitions. Mean user CPU changed from
3.8150 to 4.0925 seconds and peak resident size from 354418688 to
354271232 bytes. Retired instructions changed by 0.10%.
Other builds and package checks were running. No speedup is claimed.

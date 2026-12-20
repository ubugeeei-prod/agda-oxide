# Keep inferred proof relations in ordinary operand checking

Release A (213fc8424) and B (the [change](../../../decisions/2850_inferred_path_macros.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1350 and 1.0350 seconds
of user CPU. Maximum resident sizes were 202063872 and 201916416
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1125
and 2.2125 seconds with peak resident sizes of 294109184 and 291930112 bytes.

Mean user CPU increased by 0.10 seconds on Function-universe and
decreased by the same amount on Substitution under concurrent load.
The last run includes a wall clock interruption. Retired instructions
changed by less than 0.3% on both inputs. No speedup is inferred.

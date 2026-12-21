# Wait for non-eta pattern domains in nested arguments

Release A (63c075d7c) and B (the [change](../../../decisions/3399_non_eta_pattern_domains.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2375 and 1.2100 seconds
of user CPU. Maximum resident sizes were 204537856 and 204587008
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7625
and 1.8050 seconds with peak resident sizes of 272990208 and 273039360 bytes.

Peak RSS increased by 49152 bytes on each original control.
Function-universe used 2.4% more user CPU. After the native tests,
[Substitution](substitution_sequential.tsv) averaged 0.9375 and 0.9125 s.
[Function-universe](function_universe_sequential.tsv) averaged 1.8300
and 2.0025 s, including a 2.62 s B sample. A further
[repeat](function_universe_repeat.tsv) averaged 1.7900 and 1.8000 s
with identical peak RSS of 272875520 bytes. Output matched on all runs.
The higher times vary in magnitude. The last two series differ by less
than 0.02% in mean retired instructions within each series.

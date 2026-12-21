# Stop optional call inspections that require replay

Release A (80fdb8c76) and B (the [change](../../../decisions/3355_optional_call_replay.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9675 and 1.0200 seconds
of user CPU. Maximum resident sizes were 205701120 and 204603392
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7850
and 1.9300 seconds with peak resident sizes of 273399808 and 273760256 bytes.

The first runs used 5.4% and 8.1% more mean user CPU under concurrent
load. The [Substitution repeat](substitution_repeat.tsv) averaged 1.5200
and 1.5450 seconds with peaks of 205406208 and 204439552 bytes. The
[Function-universe repeat](function_universe_repeat.tsv) averaged 2.6100
and 2.3100 seconds with peaks of 274694144 and 275152896 bytes. Outputs
matched throughout. Mean instruction counts differed by less than 0.2%
in each comparison. The repeat still showed a small CPU increase for
Substitution and a small peak memory increase for Function-universe.
These controls do not establish a general speedup.

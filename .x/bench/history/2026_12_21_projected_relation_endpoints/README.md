# Inherit the endpoints of a projected relation

Release A (bbdb93a83) and B (the [change](../../../decisions/3373_projected_relation_endpoints.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0950 and 1.0275 seconds
of user CPU. Maximum resident sizes were 205668352 and 204996608
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8275
and 1.7600 seconds with peak resident sizes of 274268160 and 273973248 bytes.

Mean retired instructions changed by less than 0.1% on both controls.
Both mean CPU times and both peaks were lower, but overlapping work
varied. These runs do not demonstrate a general speedup.

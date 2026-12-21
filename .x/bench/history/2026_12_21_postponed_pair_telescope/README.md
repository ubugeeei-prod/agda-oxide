# Check a pair field against its postponed implicit telescope

Release A (0e8743f70) and B (the [change](../../../decisions/3410_postponed_pair_telescope.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1700 and 1.1175 seconds
of user CPU. Maximum resident sizes were 204488704 and 205078528
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7375
and 1.7425 seconds with peak resident sizes of 273612800 and 273547264 bytes.

B also includes the intervening lossy inference change in `52a7be031`.
The controls measure the combined change. Peak RSS rose by 589824
bytes in Substitution and fell by 65536 bytes in Function-universe.
The latter used 5 ms more mean CPU. Neither result establishes a
speedup. The structure identity principle now reaches line 278
instead of 196 and remains outside the checked paths.

# Refresh pattern lambda captures after a nested split

Club's TypeCheck splits a typed application twice. The second split
refines a variable that already occurs in the first index. When checking
the next postponed pattern lambda, the generated function still takes
every slot of the branch as a capture. Its placeholder takes only the
accessible ones. In the reduced example the older index still reads
`erase n` after the split has made n equal to `suc x`. The unifier
correctly refuses to let n escape.

For a postponed pattern lambda with defined slots, refresh its evaluated
reference in the branch context before solving the placeholder. This is
one extra readback and evaluation under the usual limits. Keep the
ordinary scope, coverage and final obligation checks.

Agda 2.8.0 with --double-check and the native tests accept the nested
example and reject both a wrong result type and an open hole. The
baseline fails TypeCheck at 51:3. All four modes now agree on TypeCheck
and Main. Whether a more selective refresh is worthwhile remains open.
See the [control measurements](../bench/history/2026_12_18_refined_captures/README.md).

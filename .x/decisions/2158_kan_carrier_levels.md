# Compare Cubical compositions after checking carrier levels

A solution for the implicit carrier of a polymorphic composition
can determine its level. The occurrence inside an endpoint already
substitutes an interval endpoint for a local variable. Solving the
level at this occurrence may no longer be pattern unification.

After ordinary endpoint comparison fails and its assignments are
rolled back, settle the pending type obligations in their original
contexts. This checks the solution against its declared sort. The
existing typed comparison still has to establish both endpoints and
compare partial walls throughout their common face.

A related case arises while comparing types indexed by compositions.
After a failed comparison of two applications of the same local
family in Cubical mode, use the existing bounded carrier check. Keep
the original obligations for the final check. Only a newly solved
meta warrants one more attempt. Exclude cumulativity, rewriting and
operand capture as with the existing carrier check.

The previous 16-entry budget handles Kitcat's first binary family
at line 964 but leaves an earlier carrier unresolved in the larger
telescope at line 1026. Use a fixed 32-entry budget for this retry.
The existing join path stays at 16. Larger families can still fail
when a relevant obligation lies beyond the bound.

Kitcat also prints a function re-exported by its enclosing module.
Resolve the published spelling to an original function under that
module with the same short name. Check the display graph using that
function's identity, including return paths through the export.

[Verification and costs](../bench/history/2026_12_16_kan_carrier_levels/README.md)
cover all three changes.

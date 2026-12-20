# Keep recursive field witnesses in lifted pattern lambdas

The [capture change](../../../decisions/2905_recursive_field_witnesses.md) moves
`standard_library_meta/Tactic/Try.agda` past the termination check at
line 87. It still stops at 238:15 on a withheld reflection result.
There is no new ledger entry. The combined build with `0d1c6ac42`
passes 536 named cases and lint. It also accepts the four new
Cubical Mini inputs in reference mode with unchanged definition counts.

The [two ABBA rounds](controls.tsv) use the release reference checker
on pinned Tactic.Eta with the three manifest include roots and one job.
A is `6f1f5e2b2`. B adds only the helper change. Every run checked
13 definitions. Median user time was 4.57 s for A and 4.56 s for B.
Peak RSS reached 352124928 and 352141312 bytes respectively.

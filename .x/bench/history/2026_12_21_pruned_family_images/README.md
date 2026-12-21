# Solve a newly pruned family at a shared image

Agda Unimath's `finitely-enumerable-types` formerly stopped at
245.19 because the split on reflexivity could not see the family.
All four release evaluators now check 68 definitions. Agda 2.8.0
also accepted the pinned input with double checking.

[Seventeen reduced cases](probes.tsv) compare exit codes for the
four evaluators and Agda 2.8.0 with double checking. Eight positive
cases pass and eight invalid cases fail in all five columns. The
extra positive `feover` still fails locally when the map was inferred
before its consumer. The direct, projected, swapped, shifted and
escaping cases also exercise the boundary in native tests.
Lint and 1,636 named cases passed.

[Two ABBA runs](controls.tsv) on `foundation/automorphisms` compare
the release at `121dfd755` (A) to this change (B). Both check 20
definitions with one reference job and compact diagnostics. Mean
user time rose from 1.245 to 1.268 s under load. Peak RSS rose from
156,286,976 to 156,434,432 bytes.

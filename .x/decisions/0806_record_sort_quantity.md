# Check record sorts at compile time

A record's telescope already binds variables mentioned in the sort.
Its direct sort check previously used the enclosing quantity, so an
erased level could appear in the parameter type but failed in the
result universe. Check the sort in the same compile-time mode used
for other declarations. Restore the enclosing quantity before creating
the record and checking its body.

Agda 2.8.0 with double checking and agx accept the explicit and
generalized level examples, including the explicit example with
`--without-K`. Both reject returning the level at run time and a
field whose sort is too large. In the combined case of an oversized
field using an erased level with `--without-K`, agx still diagnoses
the erased use in the field before it gets to the size check.

Haskell.Prim.Strict now checks three definitions. Haskell.Extra.Erase
reaches the local instance at line 61. See the
[control](../bench/README.md#record-sorts).

# Declare a line in erased cubical mode

Kitcat's [circle](https://github.com/biocini/kitcat/blob/c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37/src/HData/Circle/Type.lagda.md)
needs the point constructor in scope when checking the type of the
loop. The full cubical guard protected two different operations. It kept
earlier constructors private until the positivity check and it confined
path validation to a mode supporting higher dimensions.

Expose earlier constructors inside the declaration in both cubical
modes. Restore the outer scope before checking positivity. In erased
cubical mode require a single path over the declared unindexed datatype.
Open the family at a fresh interval coordinate and check its parameters.
Each endpoint must be a saturated point constructor of that datatype or
a bare constructor field. Keep the universe and positivity checks.
Squares, indexed paths and splitting stay outside this extension.

As in Agda 2.8.0's
[constructor check](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/Data.hs#L259-L298),
an explicit `@0` constructor checks its signature in compile-time mode.
The existing quantity table still forbids its use at run time. Ordinary
paths can be used with live interval coordinates. A live constructor
cannot name an erased point in its boundary.

[Controls and measurements](../bench/history/2026_12_16_erased_cubical_lines/README.md)
cover four complete files and a valid unsupported square. The remaining
question is which first-order splits can use the existing boundary
checker without exposing erased constructor fields.

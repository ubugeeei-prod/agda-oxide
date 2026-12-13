# Measure primitive source checks and builtin imports separately

The pinned Agda 2.8.0 fixture supplies files under `src/data/lib/prim`.
Checking these files as application sources from an include directory
and importing the installed builtins exercise different contracts.

Agda [classifies builtin files](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Interaction/Library.hs#L203-L228)
relative to its primitive library directory and a known file set.
The [file identity](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Monad/State.hs#L350-L369)
matters to the safe-mode rules. Keep the ordinary
[pragma checks](0481_typed_pragma_options.md) for user inputs.
A matching basename or module spelling is insufficient evidence of origin.

All 36 installed sources matched the fixture byte for byte. Agda and
agx accepted [36 small importers](../bench/history/2026_12_13_category_and_primitive_checks/primitive_imports.tsv)
with the flags on each importer. Importing a builtin does not exercise
every operation or check the complete source of that builtin in agx.

For independent controls copy the Bool and IO files outside the primitive
directory and change only the module declarations to CopyBool and CopyIO.
Agda and agx reject CopyBool at the first COMPILE pragma on line 13.
Both reject CopyIO. Agda first reports unsafe POLARITY at line 6 and agx
reports an unsafe postulate at line 5. The controls explain why a higher
import count cannot replace the direct source measurement.

A future check of installed primitive sources would need an explicit
account of which files and operations the implementation provides.
Keep that question separate from the existing untrusted source fixture.

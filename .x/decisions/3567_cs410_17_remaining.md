# Keep the CS410-17 checks at the pinned teaching configuration

CS410-17 has 8 recorded successes out of 24 files. Check all 16
remaining roots with the same three include directories. Selecting
only one directory would hide duplicate exercise or lecture names.

Agda 2.8.0 rejected 11 roots. Five diagnostics concern duplicate
module names, three concern interaction holes and three concern
termination. In particular, Lec6Done needs a productivity check for
unfoldr. Keep the pinned options even where the diagnostic suggests
adding guardedness.

Of the five roots accepted by Agda, exercises/Ex1.agda explicitly
allows unsolved metas and leaves vHead open at 49.12. The other
four request type-in-type. Preserve the [universe policy](0030_dependent_type_checking.md)
and the requirement to discharge every goal. All four ag2o evaluators
reject all 16 roots with matching output per file. The first ag2o
error may differ from the first upstream error.

See the [per-root comparison](../bench/history/2026_12_22_cs410_17_remaining/README.md).
Revisit the ambiguous names if the fixture include paths change.
No changes to the inputs, flags or success ledger follow from this audit.

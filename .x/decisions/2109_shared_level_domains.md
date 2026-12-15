# Infer the sort of a shared domain hole

Under `--level-universe`, `Level` inhabits `LevelUniv`. Checking the
annotation of `{ℓ k : _}` against a fresh `Set` therefore fails when
a later binder uses `Set ℓ`. The omitted-domain path already allows that
constraint to determine the domain.

For a written underscore in a Pi or a module parameter, allocate one
domain metavariable and share it across the group. Preserve the hole's
source position. The Pi checker recovers the sort after the codomain,
and the module checker still requires the domain at module close. A
different annotation follows its existing checking path.

The colocated `telescopes.agda` example computes a projection at two
distinct levels. Agda 2.8.0 and all four Ag2O modes check the example.
Both also reject using one member of the group as a level and another
as a type, and reject unused holes in both parameter lists. The native
expression and telescope suites passed 113 and 11 cases respectively.

[The TypeTopology replay](../bench/history/2026_12_16_shared_level_domains/README.md)
covers the three newly checked Dominance files. Whether to infer other
sorts outside Set for written holes, such as interval domains under
cubical options alone, remains open.

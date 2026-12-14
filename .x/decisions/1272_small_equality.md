# Rewrite with equality in Set

[PLFA's Equality chapter](https://github.com/plfa/plfa.github.io/blob/e5cf3cfc81b95c09e3a648aee5012722ad80f116/src/plfa/part1/Equality.lagda.md#L28)
declares equality in a single universe, binds it with `BUILTIN EQUALITY`
and uses the proof in `rewrite`. The declaration passes the existing
[Agda builtin check](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Rules/Builtin.hs).
The earlier abstraction code always required a level argument.

Recognize the specific type `{A : Set} → A → A → Set` with parameters
`A` and the left endpoint and one index. Check the full types of the
relation and its sole fieldless constructor by conversion. For this
case alone, insert level zero in the internal rewrite description and
omit the level when constructing the actual equation. A named
`with` equation must have its carrier in Set. The generated helper still
passes the existing kernel check and constructor splitting continues
to enforce `--without-K`.

Keep the existing standard equality requirement for primitive
operations. Supporting other fixed universes or different source and
target universes remains open. The [comparison](../bench/history/2026_12_14_small_equality/README.md)
records those limits and the measured effect on universe-polymorphic
rewrites.

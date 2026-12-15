# Builtin modules

Embed the sources of the builtin modules that Agda programs import, so a
distributed Ag2O needs no Agda installation. `Agda.Primitive` is provided by the
kernel itself and is not listed here.

The sources declare the public names, fixities, and `BUILTIN` bindings of
Agda’s builtin library. Ag2O checks them through its module pipeline.

`Library` owns the ordered inventory and resolves names to source text.
The private modules `Builtin_types`, `Builtin_scalars`, `Builtin_cubical`
and `Builtin_reflection` hold the embedded Agda sources. The scalar module
also builds the three literal converter classes.

Embedded: `Agda.Builtin.Bool`, `Nat`, `List`, `Maybe`, `Equality`, `Unit`,
`Sigma`, `Strict`, `Char` and `Char.Properties`, `String` and
`String.Properties`, `Int`, `Word` and `Word.Properties`, and the literal
converter classes `FromNat`, `FromNeg`, and `FromString`. The strict operations
are kernel primitives with checked dependent signatures. The library also
includes declarations for floats, reflection, coinduction, sizes, IO,
`Agda.Primitive.Cubical`, and the cubical modules `Path`, `Sub`, `HCompU`,
`Equiv`, and `Glue`.
Some primitive applications remain neutral during evaluation.

`HCompU`, `Equiv`, and `Glue` embed Agda 2.8.0's builtin sources under the
[Agda MIT license](agda_license.txt). See
[decision 0672](../../../.x/decisions/0672_universe_gluing.md) for the
universe boundary checks and [decision 0674](../../../.x/decisions/0674_glue_types.md)
for gluing along equivalences.

The safe model states arithmetic laws that the kernel's literal fast paths must
agree with. It also pins, as equations that upstream Agda checks by evaluation,
the results of the character, string, and integer primitives on chosen inputs:
escapes, Unicode classification and case mapping, display, list conversion, and
the integer limits. Agreement of the kernel with these laws and results is
checked by the executable kernel cases, not proved. `resolve-same` shows that
choosing the indexed lookup or falling back to the original gives one answer
whenever the index agrees with the original.

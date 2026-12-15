# Matching a sealed scrutinee

[Decision 1421](../../../decisions/1421_sealed_matches.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

Graded Type Theory passes **165 of 472** files. The eight additions
bring the [previous 3,253](../2026_12_15_constructor_instances/current.txt)
to **3,261 of 9,424** (34.60%), including 87
[explicit-root checks](../2026_12_15_explicit_roots/README.md).
These files depend on the standard library. Totals with one Cubical
version are 3,208 with v0.9, 3,211 with 2d159b4d and 3,259 with f92da774.

## Replay

At dd7c89ff the checker cannot select `refl` at 147:14 in
`Definition/Typed/Properties/Admissible/Quotient/Primitive.agda`.
In a scratch copy replacing `refl $ …` with `refl (…)` allowed all
864 definitions to check. The count uses the unchanged file.

Agda 2.8.0 checked imports of all eight modules using the
[pinned library list](../2026_12_15_substitution_conversion/README.md#original-sources).
Pass the eight original paths in list order in one invocation
per [evaluator](../2026_12_15_qualified_sections/README.md#replay).
All four modes checked 5,297 definitions with matching stdout and
empty stderr. The next diagnostic in Decidable.Internal.Substitution
is a constructor parameter mismatch at 202:14.

The [reduced tests](../../../../agda-oxide/semantics/elab/driver/elab_test.ml)
use a function named `step` that matches on an opaque call to `hide`.
Agda with `--no-libraries --double-check` and the four Ag2O modes
agree on three positive and four negative cases. These include two
additional controls using `step (s (hide x))` and `step (s z)`.
The first leaves a rigid variable and the second stays ambiguous.

## Common work

Check `Definition/Typed/Substitution/Primitive/Primitive.agda` with
one job, reference evaluation and the same roots. On Apple silicon
with pinned OxCaml, run `/usr/bin/time -lp` in before, after, after,
before order. All runs printed identical results for 1,519 definitions.

| Version | User seconds | Instructions (billions) | Peak RSS (bytes) |
| --- | --- | --- | --- |
| Before | 7.23, 9.35 | 70.405, 70.686 | 856883200, 857653248 |
| With sealed matches | 7.49, 7.98 | 70.540, 70.707 | 858226688, 858783744 |

Average instructions rose 0.11% and maximum RSS rose 0.13%.
The timing samples overlap under concurrent load.

# Qualified operators with an internal hole

[Decision 1415](../../../decisions/1415_joined_sections.md) · [New files](additions.txt) · [Cumulative list](current.txt)

## Additional projects

Graded Type Theory reaches **145 of 472** files. Seven checks bring
the [previous 3,234](../2026_12_15_pattern_operator/current.txt)
to **3,241 of 9,424** (34.39%), including 87
[explicit-root checks](../2026_12_15_explicit_roots/README.md).
All seven use the standard library. The totals with a single
Cubical version are 3,188 with v0.9, 3,191 with 2d159b4d and
3,239 with f92da774.

## Replay

At 49d24e90 the checker fails to parse the operator at 325:91 of
`Definition/Untyped/Erased.agda`. The section fix on f70af1fb checks
3,345 definitions per evaluator. Run the [same four modes and two
include roots](../2026_12_15_qualified_sections/README.md#replay) on
the first five and last two paths of the list separately. All four
returned identical stdout and empty stderr. Agda 2.8.0 checked a module
importing the seven originals with the pinned library flags. The
[additional verification caveat](../2026_12_15_pattern_operator/README.md#original-sources)
also applies to the dependency of `Graded/Heap/Typed.agda`.

The next failure is an unsolved implicit in `Definition/Typed/Size.agda`
at 40:28. This file is excluded.

## Common work

Copy the original Erased module to `joincontrol.agda`, rename its
module to `joincontrol` and replace `t U.[ σ ⇑ ] U.[_]₀` at line 325
with `(λ z → t U.[ σ ⇑ ] U.[ z ]₀)`. Run the reference checker with
the same exported roots and a single job on Apple silicon with pinned
OxCaml. All four runs returned byte-identical output for 776 definitions.
The control is excluded from coverage.

| Version | User seconds | Instructions (billions) | Peak RSS (bytes) |
| --- | --- | --- | --- |
| 49d24e90 | 6.13, 6.18 | 43.404, 43.353 | 619249664, 618921984 |
| With joined sections | 6.07, 6.11 | 43.333, 43.329 | 618446848, 620036096 |

`/usr/bin/time -lp` in before, after, after, before order shows a
0.11% drop in average instructions and a slightly higher maximum RSS.
These two pairs under concurrent load do not establish a speedup.

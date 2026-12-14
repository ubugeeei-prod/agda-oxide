# Graded substitutions and opaque congruence

[Decision 1408](../../../decisions/1408_substitution_conversion.md) · [Files, counts and batches](additions.tsv) · [Cumulative list](current.txt)

## Additional projects

[Graded Type Theory](https://github.com/graded-type-theory/graded-type-theory/tree/fbe73619ae020bee2ca5caabf97903d1eef5df7d)
now has **120 of 472** modules checked, up from 87. The 33 newly verified
paths bring the [previous 3,183](../2026_12_15_inline_selectors/current.txt)
to **3,216 of 9,424** across 47 projects (34.13%). This includes 87
[explicit-root checks](../2026_12_15_explicit_roots/README.md). The new
files use the standard library and are independent of Cubical. Totals
with a single Cubical revision are 3,163 with v0.9, 3,166 with 2d159b4d
and 3,214 with f92da774.

## Original sources

In individual reference checks at `96c8b7fc`, 32 files failed and
`Graded/Modality/Instances/Zero-one-many.agda` already passed with
2,934 definitions. The 32 failures grouped by their first diagnostic
were 20 in Untyped.Properties at 2583:7, six in Erasure.Target.Properties.Substitution
at 368:5 and six in Mode.Instances.Zero-one at 282:49.

At `96c8b7fc`, checking `Definition/Untyped/Properties.agda` fails at
2583:7. With only the constructor comparison, it reaches an unsolved
argument at 4683:74. With both changes, it checks 721 definitions.
In each of four evaluators the full table checked 18,399 definitions
with byte-identical stdout and empty stderr. Run once per numbered
batch in table order with the pinned standard library at `2a5a0dec`.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include .x/fixtures/git/graded_type_theory \
  --include .x/fixtures/git/standard_library/src "$@"
```

Agda 2.8.0 also checked all 33 modules. Export both pinned repositories
into separate directories. Put the absolute paths of their two
`.agda-lib` files in a private library list. In the Graded Type Theory
root, create a module importing the table's dotted names in order.
Run `agda --no-default-libraries --library-file="$LIBRARIES" checked1009.agda`.
The first 22 imports and their dependencies reused interfaces from
a shorter driver. The full driver checked the remaining imports.

The colocated `unify.agda` checks 1,086 definitions with both Agda
`--double-check` and all four native evaluation modes. A different
constructor and a different second component in the reduced cases
each give type errors.

## Same-output cost

For a shared prefix, use lines 1–2576 of the original Properties file.
Change only the module name to `checkedprefix`, save at the library
root, then use the reference command above under `/usr/bin/time -lp`.
The workspace OxCaml builds ran on an Apple M2 Max under concurrent load.
All four invocations printed identical output for 429 definitions.

| Build in execution order | User seconds | Instructions | Maximum RSS in bytes |
| --- | ---: | ---: | ---: |
| 96c8b7fc | 3.13 | 26,065,483,223 | 310,935,552 |
| With conversion changes | 3.67 | 25,963,424,825 | 309,280,768 |
| With conversion changes | 3.70 | 25,966,441,457 | 310,018,048 |
| 96c8b7fc | 3.43 | 26,005,179,776 | 310,509,568 |

User time rose in both pairs even though instruction counts fell
slightly. This comparison establishes no speed improvement.

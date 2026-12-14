# Opening records in partially applied modules

[Decision 1410](../../../decisions/1410_record_module_visibility.md) · [New files](additions.txt) · [Cumulative list](current.txt)

## Additional projects

Graded Type Theory now passes **124 of 472** modules, up from 120.
The [previous 3,216](../2026_12_15_substitution_conversion/current.txt)
plus four new files give **3,220 of 9,424** across 47 projects (34.17%).
This includes 87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
All four additions are independent of Cubical. The totals using only
one Cubical version are 3,167 with v0.9, 3,170 with 2d159b4d and
3,218 with f92da774.

## Replay

At Graded Type Theory fbe73619 and standard library 2a5a0dec, the
previous checker reported four arguments for a two-argument module.
Agda 2.8.0 checked a module importing all four originals using the
[previous library setup](../2026_12_15_substitution_conversion/README.md#original-sources).
With the section change on ee4cb7e1, all four evaluators checked
4,916 definitions in total per run, with identical stdout and empty stderr.
Pass the four paths in list order as arguments.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include .x/fixtures/git/graded_type_theory \
  --include .x/fixtures/git/standard_library/src "$@"
```

| Instance | Previous failure | Definitions |
| --- | ---: | ---: |
| Affine | 505:5 | 915 |
| Erasure.Properties | 744:5 | 1,828 |
| Information-flow | 819:5 | 1,157 |
| Nat | 233:7 | 1,016 |

Nat-plus-infinity advances past 1616:5 but fails at 1641:35 and is excluded.

## Common work

Use lines 1–218 of `Graded/Modality/Instances/Nat.agda` in an exported
checkout, changing the module name to `sectionprefix`. This includes
the partial application at line 153 and stops before the failing open.
On Apple silicon with pinned OxCaml, run the single-job reference check
under `/usr/bin/time -lp` in before, after, after, before order. All four
runs produced identical output for 765 definitions.

| Version | User seconds | Retired instructions (billions) | Peak RSS (bytes) |
| --- | --- | --- | --- |
| f4e5546d | 3.51, 3.96 | 29.908, 29.978 | 689340416, 689258496 |
| With section change | 3.48, 3.98 | 29.929, 29.976 | 689258496, 689373184 |

The small change in instruction count (+0.03% on average) lies within
the spread of each pair. Concurrent checks make elapsed time noisy.

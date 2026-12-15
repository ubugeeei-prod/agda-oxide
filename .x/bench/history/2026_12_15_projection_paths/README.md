# Projections in local contexts

The [previous 478](../2026_12_15_bicategory_monads/categories.txt)
plus [these 3 modules](additions.txt) bring agda-categories to
[**481 of 502**](categories.txt) (95.82%).

[Decision 1436](../../../decisions/1436_projection_paths.md) covers
the two steps integrated as b9ed27bd and 62b72d9c. The preceding
projection optimization exhausted the default budget on all three files.
Use the [bicategory command](../2026_12_15_bicategory/README.md) on
one root per process. In all four modes the counts agreed.
Times and peak RSS are in reference, cached, native and projection
order on a shared machine.

| Module | Definitions | Elapsed s | Peak RSS bytes |
| --- | ---: | --- | --- |
| Bicategory.Bigroupoid | 967 | 9.72 / 6.22 / 7.87 / 6.41 | 850952192 / 850968576 / 851410944 / 848347136 |
| Pseudofunctor.Identity | 676 | 6.61 / 6.34 / 6.91 / 6.54 | 706543616 / 708362240 / 707821568 / 696565760 |
| Pseudofunctor.Composition | 1527 | 7.40 / 8.16 / 7.11 / 10.57 | 1019101184 / 1018953728 / 1020706816 / 1014710272 |

Agda 2.8.0 accepted these imports in a driver with 25 related modules.
Use clean exports of the manifest pins as c and s, including the pinned
standard library v2.4. As in the [earlier upstream check](../2026_12_13_category_and_primitive_checks/README.md#upstream-source-check),
run `agda --no-libraries --warning=noUnsupportedIndexedMatch -i c/src -i s/src -i . check_categories.agda`.

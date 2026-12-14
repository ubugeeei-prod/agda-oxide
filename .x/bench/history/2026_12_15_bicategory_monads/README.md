# Bicategory monads and objects

The [previous 470](../2026_12_15_projection_renaming/categories.txt)
plus [these 8 modules](additions.txt) bring agda-categories to
[**478 of 502**](categories.txt) (95.22%).

At 4db98320 all four evaluation modes checked the same eight roots
in one invocation per mode, with identical stdout and empty stderr.
Use the [bicategory command](../2026_12_15_bicategory/README.md)
and supply additions.txt in file order. The counts below omit the
common Categories.Bicategory prefix. The additional Bimodules root
requires a [separate batch](../2026_12_15_projection_renaming/README.md).

| Module | Definitions |
| --- | ---: |
| Construction.LaxSlice | 1446 |
| LocalCoequalizers | 265 |
| Monad | 482 |
| Monad.Bimodule | 283 |
| Monad.Bimodule.Homomorphism | 364 |
| Monad.Properties | 371 |
| Object.Product | 91 |
| Object.Terminal | 84 |

Agda 2.8.0 accepted these imports in a driver with 25 related modules.
Use clean exports of the manifest pins as c and s, including the pinned
standard library v2.4. As in the [earlier upstream check](../2026_12_13_category_and_primitive_checks/README.md#upstream-source-check),
run `agda --no-libraries --warning=noUnsupportedIndexedMatch -i c/src -i s/src -i . check_categories.agda`.

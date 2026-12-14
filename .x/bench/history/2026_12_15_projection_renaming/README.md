# Renaming projection signatures

The [previous 464](../2026_12_15_bicategory/categories.txt)
plus [these 6 modules](additions.txt) bring agda-categories to
[**470 of 502**](categories.txt) (93.63%).

[Decision 1433](../../../decisions/1433_projection_renaming.md) describes
the step and memory controls. With the [bicategory command](../2026_12_15_bicategory/README.md)
run the first three paths separately and the last three as a group.
All four modes checked the same counts. The three grouped modules
Bimodules, Bimodules.Properties and Pseudofunctor.Hom reported
237, 321 and 419 definitions at 4db98320. A longer invocation with
eight preceding roots exhausted the shared budget on Bimodules.

## Cost

The previous binary (SHA-256 prefix 053011893d90) exhausted the
default limit on Extras in reference mode in 30.80 s with 1337802752
bytes peak RSS. With the change (206704c3da9c, integrated as 4db98320)
the first three paths took 6.32–6.73 user seconds each. Columns below
list elapsed seconds and maximum RSS bytes under concurrent load,
in reference, cached, native and projection order.

| Path | Definitions | Elapsed s | Maximum RSS bytes |
| --- | ---: | --- | --- |
| Bicategory.Extras | 402 | 11.00 / 24.23 / 20.30 / 14.33 | 727678976 / 724713472 / 726892544 / 713801728 |
| Pseudofunctor | 539 | 21.59 / 23.14 / 21.69 / 9.47 | 702857216 / 708575232 / 707330048 / 697008128 |
| Bicategory.Opposite | 256 | 23.92 / 22.61 / 18.84 / 8.71 | 704282624 / 701890560 / 701546496 / 698286080 |

Agda 2.8.0 accepted these imports in a driver with 25 related modules.
Use clean exports of the manifest pins as c and s, including the pinned
standard library v2.4. As in the [earlier upstream check](../2026_12_13_category_and_primitive_checks/README.md#upstream-source-check),
run `agda --no-libraries --warning=noUnsupportedIndexedMatch -i c/src -i s/src -i . check_categories.agda`.

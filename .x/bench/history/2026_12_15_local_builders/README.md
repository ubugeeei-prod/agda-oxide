# Local record builders

The [previous 481](../2026_12_15_projection_paths/categories.txt)
plus [this construction](additions.txt) bring agda-categories to
[**482 of 502**](categories.txt) (96.02%).

[Decision 1437](../../../decisions/1437_local_builders.md) covers
the specialization in f6309d7f. Before the change the original root
exhausted the default budget. Use the [bicategory command](../2026_12_15_bicategory/README.md)
on the single path in additions.txt. Binary 7c7aee2553e7 (SHA-256
prefix) checked 181 definitions in each mode.

| Mode | Elapsed s | Maximum RSS bytes |
| --- | ---: | ---: |
| reference | 5.48 | 580337664 |
| cached | 5.19 | 580337664 |
| native | 5.40 | 580960256 |
| projection | 5.51 | 579944448 |

## Narrowing the optimization

With 0089f8fc, Bigroupoid in reference mode still checks 967 definitions.
Maximum RSS fell from 1098104832 to 842530816 bytes and user time
rose from 6.74 to 7.58 seconds. The 1-Category control kept its
792-step synthetic bound and the original checked 181 definitions.
Under the same 1-Category command the narrowed binary f2063111042d
gave the following results. All four modes also checked Bigroupoid,
Pseudofunctor.Identity and Pseudofunctor.Composition unchanged.

| Mode | Elapsed s | Maximum RSS bytes |
| --- | ---: | ---: |
| reference | 6.33 | 512327680 |
| cached | 5.65 | 512245760 |
| native | 5.10 | 512770048 |
| projection | 5.36 | 519340032 |

## Original imports

Agda 2.8.0 accepted this import in a driver with 25 related modules.
Use clean exports of the manifest pins as c and s, including the pinned
standard library v2.4. As in the [earlier upstream check](../2026_12_13_category_and_primitive_checks/README.md#upstream-source-check),
run `agda --no-libraries --warning=noUnsupportedIndexedMatch -i c/src -i s/src -i . check_categories.agda`.

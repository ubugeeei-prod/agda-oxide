# Pinned Agda fixture compatibility at c4bb382e

The [five-fixture run](all/results.json) used a clean Darwin arm64
development build at `c4bb382ebbb4aa8ca126ffa3bcee03c024dae08f`, eight
workers, a 30-second deadline per source and 65,536 bytes per output
stream. The collector returned a nonzero status for 57 incomplete
checks. There were no internal, I/O, process or output-limit failures.

| Fixture | Accepted | Rejected | Timed out | Resource limit |
| --- | ---: | ---: | ---: | ---: |
| [Standard library](all/standard_library.json) | 1,086 | 101 | 0 | 0 |
| [Cubical](all/cubical.json) | 108 | 983 | 0 | 0 |
| [agda-categories](all/agda_categories.json) | 430 | 15 | 51 | 6 |
| [agda2hs](all/agda2hs.json) | 83 | 20 | 0 | 0 |
| [Agda primitive modules](all/agda.json) | 10 | 26 | 0 | 0 |
| **Total** | **1,717** | **1,145** | **51** | **6** |

## Changes since 5035c396

Every one of the [previous 1,646 acceptances](../2026_12_12_fixture_compatibility_5035c396/README.md)
still passed. Compare each fixture by path with `./x corpus compare`.
These comparisons track outcomes, not changes to diagnostics.

- The [standard library](compare_standard_library.json) gained
  Data.AVL.NonEmpty.Propositional and Data.Tree.AVL.NonEmpty.Propositional.
- [Cubical](compare_cubical.json) gained Conversion, FunctionExtensionality
  and Univalence in Cubical.Data.Equality. Of the remaining rejections,
  697 first report Cubical.Foundations.Equiv.Properties at line 195.
- [agda-categories](compare_agda_categories.json) retained all 430
  acceptances and 15 rejections. Six of the 57 previous timeouts reached
  the checker resource budget. The other 51 timed out again. The collection
  overlapped local builds and tests. It is unsuitable for timing comparisons.
- In [agda2hs](compare_agda2hs.json), all 81 previous out-of-range literal
  failures finished. Of these, 64 passed and 17 reached ordinary diagnostics.
  Two previous rejections also passed. The later focused measurement in the
  [project README](../../../../README.md#pinned-package-coverage) is separate
  from this total.
- [Agda primitive modules](compare_agda.json) retained the same verdicts.

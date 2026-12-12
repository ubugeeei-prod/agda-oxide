# Upstream checks of the pinned packages

Agda 2.8.0 accepted **all 1,187 standard library modules** in two batches.
This makes both a checker rejection and a timeout a gap in coverage of
these sources. The timeout leaves the verdict unknown.

## Standard library v2.4

Export the pinned src tree to an empty directory. Use the
[per-file results at 6812d41e](../2026_12_12_package_coverage_6812d41e/standard_library/standard_library.json)
to make two temporary files. In Accepted.agda take the 1,102 rows with
`accepted` true. In Remaining.agda take the other 85, including
Data.Rational.Solver. Preserve row order. Write UTF-8 lines with LF
terminators, starting each file as follows with its own module name.

```agda
{-# OPTIONS --guardedness --sized-types --rewriting #-}
module Accepted where
```

For every row append a plain import such as `import Data.Nat`. Strip
the prefix through src and the .agda suffix, then replace slashes with
dots. The flags on the importer let it use modules with those features.
They do not change options on the package sources. The two importers
share interfaces built from this export. Both commands returned zero
with warnings including deprecated imports.

```sh
agda --no-libraries --warning=noUnsupportedIndexedMatch -i src -i . Accepted.agda
agda --no-libraries --warning=noUnsupportedIndexedMatch -i src -i . Remaining.agda
```

| Importer | SHA-256 |
| --- | --- |
| Accepted.agda | `4a79978392c044cb358066098bc41621bf66514af7e2362f55d8ed0f1f58a6f4` |
| Remaining.agda | `d5592a90d7c146055cc6de702a0ebb6f87f774e471a328725ec1f5a9e2e87e72` |

## Cubical v0.9

Use a separate export of the pinned Cubical tree. Apply the same
module-name conversion relative to the package root, retaining the
Cubical prefix. Start each file with the module header and omit the
standard library OPTIONS line. Use the package flags for each check.

```sh
agda --no-libraries --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness -i . Accepted.agda
agda --no-libraries --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness -i . Frequent.agda
```

Agda accepted Accepted.agda importing [all 121 successes](cubical.json)
in path order. Its SHA-256 is
`cd350292eeac8a1684a813be6177b76addd60af685442af26d90bcfd56e41215`.

For Frequent.agda, take the
[earlier Cubical outcomes](../2026_12_12_package_coverage_6812d41e/cubical/cubical.json).
Group rejections by the first diagnostic's file and line. Sort by descending
count, breaking ties by the path and line string in ascending order.
The first ten sites account for 765 of the 971 rejections at that revision.
Agda accepted an importer of the ten corresponding modules. This tests
the shared dependencies. It does not check every importer that stopped
there or resolve the [endpoint discrepancy](../../../decisions/0705_square_endpoint_oracle.md).

```agda
module Frequent where
import Cubical.Foundations.Equiv.Properties
import Cubical.Categories.Constructions.BinProduct
import Cubical.Categories.Constructions.Slice.Base
import Cubical.Foundations.Cubes.Base
import Cubical.Cohomology.EilenbergMacLane.Base
import Cubical.Data.Nat.Algebra
import Cubical.HITs.FreeComMonoids.Base
import Cubical.Codata.M.MRecord
import Cubical.Data.NatPlusOne.MoreNats.AssocNat.Base
import Cubical.HITs.2GroupoidTruncation.Base
```

## agda2hs v1.4

Compare all source paths against the [Agda 2.8.0 observations](../2026_12_12_branch_coverage_7753ec97/agda2hs/observations.tsv).
All 103 passed with the manifest options. Adding `--double-check`
gave 65 upstream successes. All comparisons here use ordinary checking.

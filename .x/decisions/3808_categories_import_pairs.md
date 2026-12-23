# Trace the six remaining agda-categories roots to three import pairs

Subtracting the [496 checked paths](../bench/history/2026_12_23_categories_presheaf_completeness/categories.txt)
from the 502 tracked Agda sources leaves three pairs. In each pair
the second module directly imports the first. [Upstream Agda](3801_categories_upstream_checks.md)
accepted all six. Start each investigation at the first root and
recheck its importer separately after it passes.

| Suffix after Categories | Stop | Wall s | User s | System s | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| `Diagram.End.Parameterized` | 213:47 | 266.46 | 104.31 | 11.19 | 2,467,266,560 |
| `Diagram.End.Fubini` | 213:47 | 198.14 | 88.05 | 5.10 | 2,741,960,704 |
| `Functor.Monoidal.PointwiseTensor` | 631:82 | 466.46 | 231.90 | 5.02 | 3,224,174,592 |
| `Category.Construction.SymmetricMonoidalFunctors` | 631:82 | 718.30 | 310.30 | 69.46 | 3,141,484,544 |
| `Category.Monoidal.Construction.Kleisli.CounitalCopy` | 114:26 | 1208.40 | 370.58 | 81.03 | 6,430,113,792 |
| `Category.Restriction.Construction.Kleisli` | RSS guard | 270.71 | 165.53 | 5.19 | 8,091,189,248 |

The first five exits were checker resource diagnostics (status 3).
The positions refer to the first module in the pair. A monitor
terminated the last process after observing 7,845,024 KiB resident
against a guard of 7,550,000 KiB. We do not know where its own
budget would run out. Neither kind of stop earns file credit.

Use the [presheaf release build](../bench/history/2026_12_23_categories_presheaf_completeness/README.md)
for the first four and the release at `9c9221510` for the Kleisli
pair. The clean trees matched agda-categories `02be9337a` and the
standard library `2a5a0dec0`. Replace dots in each suffix with
slashes to obtain `$module_path`. Use one process per root with the
default checker limits. Other jobs ran concurrently.

```sh
dir=.x/fixtures/git
rtk proxy env OCAMLRUNPARAM=b,o=25 /usr/bin/time -lp ag2o check \
  --jobs 1 --eval-mode reference --diagnostics compact \
  --include "$dir/agda_categories/src" --include "$dir/standard_library/src" \
  "$dir/agda_categories/src/Categories/$module_path.agda"
```

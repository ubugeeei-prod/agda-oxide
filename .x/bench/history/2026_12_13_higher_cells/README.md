# Independent higher cell faces

Compare ce85ab7d and the [higher cell change](../../../decisions/0979_higher_cells.md)
using OxCaml 5.4.0+ox development builds on Darwin arm64. Run
`/usr/bin/time -lp agx check --include <cubical>
<cubical>/Cubical/HITs/GroupoidTruncation/Properties.agda` on the
unmodified Cubical v0.9 file. Both builds checked 12 definitions with
identical output. The four-dimensional version fails on the baseline,
so this timing uses a recursive cube with inferred faces.

Discard a warm-up pair and alternate order across [seven pairs](checks.csv).
Agda checked the evaluator specification concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.22 | 0.22 |
| User seconds | 0.21 | 0.21 |
| Peak RSS bytes | 49,676,288 | 49,692,672 |
| Retired instructions | 1,945,782,723 | 1,945,497,060 |

Median peak RSS rose by 16 KiB. The differences in peak RSS and
instruction counts were within the variation of each build.

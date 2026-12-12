# Inferred index universe controls

Compare `df0f7d13` with [decision 0971](../../../decisions/0971_inferred_index_universes.md)
using Darwin arm64, OxCaml 5.4.0+ox and Dune development builds.
The original standard library v2.4 `Effect.Monad.Partiality.All` failed
at 129:37 on the baseline and now checks all 82 definitions.

To time equal work, copy the standard library and change only line 129
in that copy from `data AllW {A}` to `data AllW {A : Set a}`.
Agda 2.8.0 double-checked both versions. The other two controls used
the pinned sources without edits. Bisimilarity exercises an omitted
datatype parameter and Properties covers a larger import graph.

For each input use `/usr/bin/time -lp agx check --jobs 1 --include SRC SRC/file`
with one file per process. Check successful output and the definition
count on every run. Discard a warm pair and alternate order for nine
measured pairs, running the changed build first on odd pairs.
The table shows medians from baseline to changed.

| Module | Definitions | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | --- | --- | --- | --- |
| [Effect.Monad.Partiality.All with explicit A](explicit.csv) | 82 | 0.18 → 0.17 | 0.15 → 0.14 | 37273600 → 37339136 | 1091331372 → 1093894753 |
| [Codata.Sized.Conat.Bisimilarity](bisimilarity.csv) | 50 | 0.06 → 0.06 | 0.05 → 0.05 | 26673152 → 26673152 | 481693962 → 487136085 |
| [Data.Nat.Properties](properties.csv) | 2099 | 0.44 → 0.45 | 0.37 → 0.38 | 94158848 → 94158848 | 2957765259 → 2958381475 |

Median retired instructions rose by 0.23%, 1.13% and 0.02% respectively.
Properties took 0.01 s longer at the median, with considerable variation
between runs. The measurements do not establish a speed improvement.

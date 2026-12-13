# Lattices, finite sets and Kan extensions

The [31 additions](added.txt) bring the [confirmed paths](checked.txt)
at f92da774 to 694 of 1,257 (55.21%). Start with the
[previous 663](../2026_12_13_lossy_unification/README.md#upstream-cubical).
Use the reference evaluator with one job, compact diagnostics and the
checkout on the include path. Leave the default limits in force.

| Group | Added | How to reproduce |
| --- | ---: | --- |
| Lattices | 14 | Import lines 1–14 of added.txt in Lattice428 |
| Finite sets and graphs | 16 | In Fin429b import LehmerCode, SumFin.Properties and SumFin as in the previous run, then lines 15–30 |
| Kan extension | 1 | Check the last file individually |

For each importer use `module NAME where` followed by one import
per line, replacing the slashes with dots and dropping the extension.
The lattice importer passed after the [level change](../../../decisions/1090_reflected_level_bounds.md).
Both groups and the separate Kan extension passed with the changes
through bcf3b764. Agda 2.8.0 accepted the larger 18-file lattice and
30-file finite set importers, plus the Kan extension. The agx attempts
on the larger groups stopped at DistLatticeSheaf.Diagram line 296,
HITs.Colimit.Base line 100 and FinSet.Induction line 89. No partial
group contributes to the count.

## Controls on Apple Silicon

Repeat the [previous paired control](../2026_12_13_lossy_unification/README.md#performance-control)
from cdeeb59e to ecd61df9. Both checked the same 52 and four definitions
in all [eight alternating pairs](pairs.csv). Concurrent work distorts
elapsed time. Median peak RSS increased by 0.35% and instructions by
0.20%.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 1.62 | 1.58 |
| User seconds | 1.185 | 1.165 |
| Maximum RSS in bytes | 130,588,672 | 131,039,232 |
| Retired instructions | 7,670,979,512.5 | 7,685,992,058.5 |

Focused checks used a single reference job and compared equal outputs.

- The explicit level control for Lattice.Base checked 377 definitions
  before and after the change. A single pair took 1.48 user seconds
  each, peaking at 161,431,552 and 160,808,960 bytes.
- The [index retry](../../../decisions/1093_independent_index.md)
  control repeated 2,000 independent last-index clashes. Six alternating
  pairs had median user time 0.04 seconds each and peak RSS of
  24,674,304 and 24,649,728 bytes.
- The [nested map](../../../decisions/1094_nested_copattern_maps.md)
  control repeated 72 copattern retracts (511 definitions). Median
  retired instructions increased 9.93%, from 123,258,447.5 to 135,494,736.5,
  with RSS increasing from 19,292,160 to 19,718,144 bytes. On the
  original Sigma.Properties (233 definitions) the change was +0.004%
  in instructions, 0.17 user seconds for both and peak RSS of
  39,952,384 and 39,804,928 bytes.

# Path constructor carriers

Compare 23ebca8c and the [inference change](../../../decisions/0976_path_carrier.md)
with OxCaml 5.4.0+ox development builds on Darwin arm64. Copy Cubical
v0.9 HITs.UnorderedPair.Base into `carrier.agda`, name the module
`carrier`, add the library flags as OPTIONS and give `swap` the result
`Path (UnorderedPair A) (x , y) (y , x)`. Both builds checked seven
definitions with identical output.

Time fresh processes with `/usr/bin/time -lp agx check --include <cubical>
--include <dir> <dir>/carrier.agda`. Discard a warm-up pair and alternate
order across [seven pairs](checks.csv). Package and evaluator checks
ran concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.22 | 0.24 |
| User seconds | 0.21 | 0.22 |
| Peak RSS bytes | 49,905,664 | 50,036,736 |
| Retired instructions | 1,903,473,387 | 1,903,740,508 |

Median wall time rose by 20 ms and peak RSS by 128 KiB. The samples
overlap, with wall times up to 0.33 and 0.35 seconds respectively.
The change restores inference on the original source.

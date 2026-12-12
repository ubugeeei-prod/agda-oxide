# Inferred cube faces

Compare 24d36241 and the [termination change](../../../decisions/0978_inferred_cube_faces.md)
with OxCaml 5.4.0+ox development builds on Darwin arm64. Copy Cubical
v0.9 HITs.GroupoidTruncation.Properties to `Both.agda`, name the module
`Both` and add the package flags as OPTIONS. In the cube clause of
`rec`, replace the first four placeholders with `(rec gB f x)`,
`(rec gB f y)`, `(λ i → rec gB f (p i))` and `(λ i → rec gB f (q i))`.
Do the same for `elim` with `elim bG f`. Both builds checked twelve
definitions with identical output.

Time fresh processes with `/usr/bin/time -lp agx check --include <cubical>
--include <dir> <dir>/Both.agda`. Discard a warm-up pair and alternate
order across [seven pairs](checks.csv). Evaluator checks ran concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.23 | 0.23 |
| User seconds | 0.21 | 0.21 |
| Peak RSS bytes | 49,725,440 | 49,676,288 |
| Retired instructions | 1,985,796,860 | 1,994,417,092 |

Median retired instructions rose by 0.43%. Peak RSS fell by 48 KiB.
Wall and user time were unchanged at this resolution.

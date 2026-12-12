# Omitted interval arguments

Compare 6271f06f and the [path change](../../../decisions/0974_synonym_paths.md)
with OxCaml 5.4.0+ox development builds on Darwin arm64. Copy Cubical
v0.9 HITs.Modulo.Base into `modulo.agda`, rename the module to `modulo`,
add the library flags as OPTIONS and write `λ i → step n i` for
`step n` in the successor case of `ztep`. Both builds checked six
definitions with identical output.

Time fresh processes with `/usr/bin/time -lp agx check --include <cubical>
--include <dir> <dir>/modulo.agda`. Discard a warm-up pair and alternate
order across [seven pairs](checks.csv). Standard library batches ran
concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.22 | 0.22 |
| User seconds | 0.21 | 0.21 |
| Peak RSS bytes | 49,790,976 | 49,856,512 |
| Retired instructions | 1,915,420,474 | 1,915,046,225 |

Median peak RSS rose by 64 KiB. The differences in peak RSS and
instruction counts were within run-to-run variation.

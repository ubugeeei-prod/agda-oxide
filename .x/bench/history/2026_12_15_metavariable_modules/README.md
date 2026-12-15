# Metavariable module layout

Compare the pinned Darwin arm64 OxCaml build at `71e8c1c8` with
two placements of `conform` in the split. Both placements check
the unchanged inputs and produce byte-for-byte identical output
for 457 definitions in PS-Lenses `FilterExample.agda` and 1,128
definitions in agda-categories
`Categories/Category/Construction/Grothendieck.agda`.

Use the [pinned projects and command](../2026_12_15_instance_search_modules/README.md).
Warm each executable once and run `/usr/bin/time -lp` in before,
after, after, before order. Compare mean retired instructions for
the first two placements. With `conform` in the checks module,
FilterExample increased 0.71% and Grothendieck decreased 0.13%.
With `conform` beside the solution operations, FilterExample
increased 0.52% and Grothendieck increased 0.09%.

The selected placement keeps the solution check beside its callers.
The table gives median relative changes over five additional pairs
with alternating order. Elapsed time varied across the concurrent
verification workload.

| Workload | Elapsed time | User CPU time | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| FilterExample | −9.14% | −1.27% | +0.37% | +0.59% |
| Grothendieck | +3.79% | −0.41% | +0.04% | +0.08% |

The [raw samples](samples.csv) include each placement and the repeat
pairs. All 23 PS-Lenses files check in reference, cached, projection,
and native mode with byte-for-byte identical output to the previous
[four-mode replay](../2026_12_15_instance_search_modules/README.md).

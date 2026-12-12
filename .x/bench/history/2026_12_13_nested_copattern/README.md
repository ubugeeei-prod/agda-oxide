# Planning a nested copattern

Compare de82bcc9 and the [planner change](../../../decisions/0970_nested_copattern.md)
on Darwin arm64 with OxCaml 5.4.0+ox development builds. Use the
[explicit control](../2026_12_13_package_coverage_de82bcc9/README.md#sized-container-inference)
of Codata.Sized.M.Properties, named `manual.agda` with module name
`manual`. Both builds produced identical output for 20 definitions.
The original with inferred arguments failed on the earlier build.

Time fresh processes with `/usr/bin/time -lp agx check --include <src>
--include <dir> <dir>/manual.agda`. Discard one warm-up pair, then
alternate order in [seven measured pairs](checks.csv).

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.09 | 0.09 |
| User seconds | 0.08 | 0.08 |
| Peak RSS bytes | 33,062,912 | 33,243,136 |
| Retired instructions | 796,578,250 | 789,147,186 |

Median instructions fell 0.93% and peak RSS rose 176 KiB. Median
elapsed time did not change at this resolution.

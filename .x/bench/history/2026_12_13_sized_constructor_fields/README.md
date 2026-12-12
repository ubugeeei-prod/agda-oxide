# Sized constructor fields

Compare the development executable at 4715b6e5 and the
[sized constructor change](../../../decisions/0959_sized_constructor_fields.md)
on Darwin arm64 with OxCaml 5.4.0+ox. Take the first 32 lines of
standard-library v2.4 Data/W/Sized.agda and change the module name to
WPrefix. Both builds check the declaration of W and its constructor
with identical output. The original file previously stopped at line 35.

Time fresh `agx check --include <src> WPrefix.agda` processes with
`/usr/bin/time -lp`. Drop a warm-up pair and alternate the order of
[seven pairs](checks.csv).

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.08 | 0.08 |
| User seconds | 0.07 | 0.07 |
| Peak RSS bytes | 31,735,808 | 31,801,344 |
| Retired instructions | 694,792,751 | 695,210,081 |

Instructions increased 0.06% and peak RSS increased 64 KiB. Wall and
user times were unchanged at the resolution of the timer.

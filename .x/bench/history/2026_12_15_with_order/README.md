# Simultaneous with-expressions

[Decision 1464](../../../decisions/1464_with_order.md)

Use the pinned OxCaml compiler and `/usr/bin/time -lp` on
`ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include "$src" "$src/Data/List/Properties.agda"`
with the standard library src directory at 2a5a0dec. The four checks
reported the same 1,720 definitions. The isolated fb92d824 change was
integrated as 947ea080.

| Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| d2a60d80 | 0.68 | 0.65 | 136396800 | 5744170168 |
| fb92d824 | 0.72 | 0.68 | 136478720 | 5742256343 |
| fb92d824 | 0.72 | 0.68 | 137166848 | 5742016388 |
| d2a60d80 | 0.71 | 0.67 | 136658944 | 5741550724 |

Wall and user time rose slightly under concurrent load while retired
instructions stayed within 0.02% on average. A separate 192-copy
control with three operands, two equations and both witnesses used
checked 771 definitions in every run. It took 0.02 seconds of user
time each, with 184785063, 184252453, 184186824 and 184625934
instructions in the same order. Whether long telescopes warrant a
different substitution representation remains open.

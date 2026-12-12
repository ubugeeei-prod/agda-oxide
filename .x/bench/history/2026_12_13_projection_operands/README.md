# Overloaded projection operands

Compare development builds at fd4f5387 and with the
[operand change](../../../decisions/0961_projection_operands.md) on
Darwin arm64, OxCaml 5.4.0+ox. The intervening archive change 112224b3
does not change the checker. Time fresh processes with
`/usr/bin/time -lp agx check --include <src> <src>/Codata/Guarded/Stream.agda`
from standard-library v2.4. Both builds returned identical output for
58 definitions. Discard a warm-up pair and alternate the order in
[seven pairs](checks.csv).

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.12 | 0.12 |
| User seconds | 0.10 | 0.10 |
| Peak RSS bytes | 37,552,128 | 37,584,896 |
| Retired instructions | 997,423,710 | 998,290,439 |

Median instructions rose 0.087% and peak RSS rose 32 KiB. The timer
showed no change. The two previously rejected clients require different
amounts of work after the fix.

# Split generalized parameters

[Decision 2124](../../../decisions/2124_split_generalized_parameters.md) · [Addition](additions.txt)

Agda Core `Rules/Typing.agda` passed Agda 2.8.0 with an isolated
library file and `--no-default-libraries`. Reference, cached, native
and projection modes each checked 102 definitions. Use
`check --jobs 1 --diagnostics compact` with includes for Agda Core
`src`, Scope `src` and agda2hs `lib/base`.

## Equivalent control

On macOS arm64 with the pinned development compiler, repeat the
reference check on `Reduce.agda` with `/usr/bin/time -lp`. A includes
[constructor patterns](../2026_12_16_constructor_pattern_notation/README.md).
B adds the split parameter and typed let changes. All eight results
matched byte for byte at 59 definitions. Median elapsed time moved
from 0.190 to 0.195 s, user time from 0.17 to 0.18 s, median
instructions rose 0.03% and peak RSS fell 0.27%.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.19 | 0.17 | 36929536 | 1430024747 |
| B | 0.19 | 0.18 | 36749312 | 1430271898 |
| B | 0.20 | 0.18 | 36896768 | 1430529468 |
| A | 0.19 | 0.18 | 36945920 | 1430032214 |
| B | 0.19 | 0.17 | 36913152 | 1430092325 |
| A | 0.19 | 0.17 | 36913152 | 1429945969 |
| A | 0.19 | 0.17 | 36929536 | 1430139977 |
| B | 0.20 | 0.18 | 36765696 | 1432351796 |

# Pattern module boundaries

Use pinned native OxCaml and reuse the original Agda source bytes from
`91e380e8e`. Run `Check.run` with fresh checking state, including import
resolution. A round visits reference, cached, native and projection.
Sum CPU time for eight rounds after one warm-up round, alternating the
build order in five trials. Report reference bytes per call and medians
of five separate eight-round runs without warm-up for retired instructions
and peak footprint under `/usr/bin/time -lp`.

## Copatterns

[Decision 1647](../../../decisions/1647_copattern_modules.md) compares
the original implementation at `91e380e8e` with the mixed-head and
path-field split. Each mode checked 90 declarations in 3,777 steps
and returned `Resource` one step short after the split.

| Build | Bytes | CPU ms per 32 checks | Instructions | Peak bytes |
| --- | ---: | --- | ---: | ---: |
| Original | 5,190,840 | 115.363, 104.475, 93.424, 100.495, 87.379 | 820,780,390 | 15,597,976 |
| Split | 5,190,840 | 89.723, 103.175, 89.714, 126.269, 91.742 | 820,563,094 | 15,729,048 |

Median CPU fell 8.71% with a wide spread. Instructions moved by −0.03%,
peak footprint rose by 131,072 bytes and reference allocation was unchanged.

## Pattern arguments

[Decision 1667](../../../decisions/1667_pattern_arguments.md) compares
the build after the copattern split with the additional argument split.
Each mode checked 95 declarations in 5,873 steps. Both builds returned
`Resource` with one step less.

| Build | Bytes | CPU ms per 32 checks | Instructions | Peak bytes |
| --- | ---: | --- | ---: | ---: |
| Before | 6,995,208 | 164.062, 173.802, 177.764, 176.862, 157.719 | 1,093,873,826 | 15,761,816 |
| After | 7,002,768 | 160.944, 169.953, 162.070, 180.857, 154.884 | 1,089,866,301 | 15,696,304 |

Reference allocation rose 7,560 bytes (+0.11%). Median instructions
fell 0.37%, median CPU fell 6.75% and peak footprint fell 65,512 bytes.
The individual timing ranges overlap.

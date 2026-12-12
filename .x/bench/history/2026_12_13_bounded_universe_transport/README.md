# Bound transport over dependent function lines

With the Darwin arm64 development build and OxCaml 5.4.0+ox, the
`990ae8e1` CLI ran out of checking steps on the unchanged Cubical v0.9
`Foundations.Cubes` module. A single run took 11.16 s wall and 10.45 s
user time, reaching 2,182,660,096 bytes maximum RSS. This failed run
is excluded from the paired comparisons.

[The guard](../../../decisions/0880_bounded_universe_transport.md)
keeps the dependent function case neutral. For Cubes, the control
is the same build with only the universe composition rule disabled.
For Bool properties, the control is unmodified `990ae8e1`. Both CLIs
in each pair returned identical successful summaries. An equivalent
invocation from the root is

```sh
/usr/bin/time -lp _build/default/agda-oxide/bin/agx.exe check --jobs 1 --safe \
  --include .x/fixtures/git/cubical \
  .x/fixtures/git/cubical/Cubical/Foundations/Cubes.agda
```

Run each process fresh, warm up once per build, then alternate order
for three pairs. Other checks ran concurrently. The table gives medians.

| Module | Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| [Cubes](control.csv) | Rule disabled | 3.55 | 3.49 | 193,626,112 | 38,384,824,845 |
| Cubes | Guarded | 3.55 | 3.47 | 193,904,640 | 38,380,125,321 |
| [Bool properties](bool.csv) | Original | 0.42 | 0.40 | 69,812,224 | 3,627,820,851 |
| Bool properties | Guarded | 0.42 | 0.40 | 69,910,528 | 3,628,917,749 |

Against those successful controls, wall medians were unchanged.
Peak RSS rose by 272 KiB on Cubes and 96 KiB on Bool properties.
The latter used 0.03% more instructions.

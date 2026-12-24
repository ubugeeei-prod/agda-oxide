# Naming large constants in stored types

[Decision 3853](../../../decisions/3853_named_constants_in_stored_types.md).
Release builds on 32-vCPU testboxes, compared with `bac59ecd6`. Each program
declares `T n = P (T (n - 1)) (T (n - 2))` and uses `T n` in one kind of
declaration. The table gives the least `--max-steps` that accepts it, to within
0.25%, without options unless noted.

| Use of the type | 16 levels before | 20 levels before | 16 after | 20 after |
| --- | ---: | ---: | ---: | ---: |
| Parameter and index of a data type | 6,365 | 36,714 | 1,197 | 1,243 |
| The same with `--cubical` | 16,710 | 107,667 | 1,203 | 1,246 |
| Record fields | 27,101 | 178,712 | 1,252 | 1,300 |
| Module parameter | 11,582 | 72,145 | 1,229 | 1,277 |
| `let` | 6,399 | 36,989 | 1,223 | 1,271 |
| `with` | 21,883 | 143,189 | 16,710 | 107,667 |
| Match on `refl` | 1,274 | 5,918 | 1,274 | 5,918 |
| Nested identity calls | 1,209 | 2,708 | 1,209 | 2,708 |

Of 19 kinds, 15 more than doubled from 16 to 20 levels before the change. The
last three rows still do. A recursive function, a generalized signature and code
around an abstract definition were also exponential and are now linear. The
regression tests use 50 levels.

Real files show no gain. Three samples of 211 files had equal output on every
file that finished under both builds. Instructions over 24 files per sample
changed by +0.04% to +0.14% (geometric mean), part of it marking by the garbage
collector. Total peak memory changed by +0.1%. Single files moved by up to 6% in
both directions (`These.agda` from 141 to 149 MB in four runs each).

No blocked Cubical module was unblocked. Of the 31 modules that hold back the
rest, 17 failed at the places recorded before and 14 reached the 130-second limit
of a loaded machine.

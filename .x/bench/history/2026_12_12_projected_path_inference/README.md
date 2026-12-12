# Projected path inference

On Darwin arm64 with OxCaml 5.4.0+ox, compare the development CLI at
`938314be` and [the change to projected paths](../../../decisions/0862_projected_path_inference.md).
Use an accepted control importing cubical path definitions. Each fresh process
checks Cubical v0.9 with its package flags and prints the same 82-definition
summary. An equivalent invocation from the repository root is

```sh
/usr/bin/time -lp _build/default/agda-oxide/bin/agx.exe check --jobs 1 --safe \
  --include .x/fixtures/git/cubical \
  .x/fixtures/git/cubical/Cubical/Foundations/Equiv/Properties.agda
```

After one warm-up per build, alternate order for [nine pairs](control.csv).
The medians include process startup, imports and checking.

| Build | Wall seconds | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.25 | 0.23 | 51,609,600 | 2,072,571,770 |
| After | 0.24 | 0.23 | 51,625,984 | 2,072,966,907 |

RSS increased by 16 KiB and instructions by 0.019%. The wall difference
is one timing tick with concurrent validation. The newly accepted
`Structures.Pointed` has different outcomes and is excluded from timing.

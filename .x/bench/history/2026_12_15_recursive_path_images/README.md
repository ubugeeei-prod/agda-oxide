# Recursive path images in the James construction

[Decision 1454](../../../decisions/1454_recursive_path_images.md) · [Additions](additions.txt) · [Cumulative list](checked.txt)

The [previous 817](../2026_12_15_nested_transport/checked.txt)
plus the new checks bring [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
to **819 of 1,257** (65.16%).

ColimitEquivalence stopped at 61:31 on 6c245808. With 88ca93b5,
integrated as a28d4d03, the two original modules below passed within
the default limits in all four modes. Maximum peak RSS across the runs
was 684,605,440 bytes. Agda 2.8.0 accepted byte-identical sources
under the Cubical library flags. Use a clean export of f92da774 for u.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$u" "$u/$FILE"
```

| File under Cubical/HITs/James | Definitions | Reference s | Cached s | Native s | Projection s |
| --- | ---: | ---: | ---: | ---: | ---: |
| Inductive/ColimitEquivalence.agda | 24 | 9.60 | 10.05 | 9.39 | 10.43 |
| Inductive.agda | 16 | 10.95 | 9.29 | 10.07 | 11.61 |

## Control

On Inductive/Reduced.agda the same command in reference mode with
/usr/bin/time -lp and pinned OxCaml gave identical output for all 50
definitions. Under concurrent load mean elapsed time rose 15.4%,
peak memory rose 0.06% and instructions fell 0.06%. No speedup is
established.

| Build | Elapsed s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: |
| 6c245808 | 11.88 | 664272896 | 83432895769 |
| 88ca93b5 | 12.21 | 664944640 | 83378452454 |
| 88ca93b5 | 12.00 | 665255936 | 83330872182 |
| 6c245808 | 9.10 | 665092096 | 83381279266 |

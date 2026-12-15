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

Reversing the run order produced the same output. Across all eight
runs, median elapsed time rose from 11.96 to 12.185 seconds (+1.88%).
Median peak RSS rose 0.27% and median retired instructions fell 0.074%.

| Build | Elapsed s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: |
| 88ca93b5 | 12.16 | 663961600 | 83340670371 |
| 6c245808 | 12.04 | 662290432 | 83409855774 |
| 6c245808 | 12.20 | 661323776 | 83434960881 |
| 88ca93b5 | 13.17 | 665681920 | 83385197723 |

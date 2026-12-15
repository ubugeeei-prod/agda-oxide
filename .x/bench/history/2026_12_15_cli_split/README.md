# CLI module boundaries

Compare the original executable at `3790a7088` and the split CLI from
[decision 1611](../../../decisions/1611_cli_modules.md) built on that
checkout with OxCaml 5.4.0+ox, Dune's development profile and the CLI's
`-O3` flags. On shared macOS arm64, run `/usr/bin/time -lp` on fresh
`ag2o check --jobs 1` processes. Each process receives the three paths
`identity.agda`, `nat.agda` and `recursive_nat.agda` under
`.x/fixtures/owned/` in that order 200 times. This includes reading
each file and printing the result. Every process exited zero. All
600-line outputs matched byte for byte, with SHA-256
`9b427739e69d79af9e94a03f22e1d0fc41b1920d0f7540108e57e80abc386840`.

[Samples](samples.csv) give launch order, seconds and peak resident bytes.
The initial split kept the serial check loop separate from the checker.
Its median peak grew by 176 KiB across 14 pairs. The scale rows are
single pairs at other root counts. The trial rows move the loop beside
the checker. The final version also shares the failure handler.

| Comparison | Build | Pairs | Median wall (s) | Median CPU (s) | Median peak bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| Initial | Before | 14 | 0.385 | 0.355 | 19,890,176 |
| Initial | After | 14 | 0.430 | 0.370 | 20,070,400 |
| Final | Control | 21 | 0.31 | 0.28 | 19,873,792 |
| Final | Split | 21 | 0.31 | 0.30 | 19,873,792 |

The final pairs alternate process order. The split used more CPU in 11
pairs and less in 10. Median paired changes were +0.01 s wall, +0.01 s
CPU and +16 KiB resident. Wall times spanned 0.22 to 1.26 s. These
shared-host measurements leave small timing differences unresolved.

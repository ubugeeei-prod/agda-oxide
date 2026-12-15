# Size comparison and polarity modules

Compare the pinned Darwin arm64 OxCaml build at `b1ddec364`
with the same source plus the module split. Use standard
library `2a5a0dec`, with its `src` directory as `S`.
Use default work limits and check each input independently.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include "$S" "$S/$FILE"
```

| Input | Definitions |
| --- | ---: |
| `Codata/Sized/Covec/Properties.agda` | 8 |
| `Codata/Sized/Colist/Properties.agda` | 121 |
| `Codata/Sized/Delay/Bisimilarity.agda` | 16 |
| `Codata/Sized/Conat/Properties.agda` | 8 |
| `Codata/Sized/Thunk.agda` | 17 |
| `Data/W/Sized.agda` | 9 |

All 24 output pairs, across reference, cached, projection, and
native mode, match byte-for-byte. Time reference checks of
Colist properties and Delay bisimilarity with `/usr/bin/time -lp`.
Warm both executables once. Run five pairs, alternating the order
of the two builds. Each timed pair checks the same definitions.

The table gives median relative changes over the five pairs.
Elapsed and user CPU measurements have centisecond resolution.

| Workload | Elapsed time | User CPU time | Peak RSS | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Colist properties | 0.00% | 0.00% | −0.11% | +0.37% |
| Delay bisimilarity | 0.00% | 0.00% | −0.31% | +0.04% |

The [raw samples](samples.csv) record both builds in run order.

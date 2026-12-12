# Reciprocal bounds on generalized levels

Measure the change to `absorb_level_maximum` alone against `1f83aadc`
on macOS arm64 with the pinned development compiler. Run one warm-up
pair and seven measured pairs, alternating order. Each fresh process
runs the following check under `/usr/bin/time -lp`.

```sh
d=.x/fixtures/git/standard_library/src
agx check --include "$d" "$d/Data/Container/Indexed/Combinator.agda"
```

Both builds checked 68 definitions with byte-identical output in each
pair. The [samples](checks.csv) give these medians.

| Build | Wall (s) | User (s) | Peak RSS (bytes) | Instructions |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 0.09 | 0.08 | 34,455,552 | 814,932,494 |
| Changed | 0.09 | 0.08 | 34,439,168 | 814,736,429 |

Timing was unchanged at this resolution. The other differences fall
within the observed variation. The newly accepted GroupoidActions
module changes the result of checking, so it cannot serve as a timing
control.

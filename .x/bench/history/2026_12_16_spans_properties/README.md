# Span bicategory properties

The [previous 484](../2026_12_15_projection_captures/categories.txt)
plus [this module](additions.txt) bring agda-categories to
[**485 of 502**](categories.txt) (96.61%).

`Categories/Bicategory/Construction/Spans/Properties.agda` was stopped
by the external memory guard at 5,668,028,416 bytes in the
[previous replay](../2026_12_15_projection_captures/replay.tsv). At
`95a9191d` the four modes checked its 219 definitions within the default
step budget. No single change was isolated as the cause.

| Mode | Wall s | Peak RSS bytes |
| --- | ---: | ---: |
| reference | 413.01 | 4836048896 |
| cached | 405.21 | 4829511680 |
| native | 414.17 | 4828250112 |
| projection | 409.37 | 4590485504 |

The four modes ran concurrently with other checks on a loaded 15-core
macOS arm64 machine (load average near 30), so wall time overstates
the cost. The previous Agda 2.8.0 run accepted the original file.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include .x/fixtures/git/agda_categories/src \
  --include .x/fixtures/git/standard_library/src "$FILE"
```

## Remaining modules

The other 17 still fail on the same build. They reduce to six roots:
`Complete/Properties/SolutionSet` (blocks six more), `Limit/Ran`,
`End/Parameterized`, `Monoidal/PointwiseTensor`,
`Monoidal/Construction/Kleisli/CounitalCopy` and
`Instance/EnrichedCats` (each blocks one more).

In SolutionSet the 72-line prefix ending at `prop` spends most of its
time in one equational chain. Metavariables there are solved to the
unfolded apex of the limit, `(Com …).terminal.⊤.N`, with bodies of up
to a million nodes, where Agda assigns `equalizer.obj` unreduced.
Ran shows the same pattern for `⊤Gd.proj`.

# Point loops and transport of a one-wall box

[Decision 1461](../../../decisions/1461_point_loop_squares.md)

Use the pinned OxCaml build, a clean Cubical f92da774 export, and
`/usr/bin/time -lp` on the following command. Check each file in a new
process. Times are elapsed seconds on Apple silicon under concurrent load.

```sh
ag2o check --jobs 1 --eval-mode reference --diagnostics compact \
  --include "$root" "$file"
```

## Constructor squares

For `Cubical/HITs/Torus/Base.agda` all runs checked 29 definitions and
gave identical output. This measures a complete control. At 2854a194 the
original BrunerieExperiments still stops at a later boundary.

| Revision | Wall s | Maximum RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: |
| 91a511ce | 6.57 | 431521792 | 56021517498 |
| a4eba05b | 5.91 | 431390720 | 56005647595 |
| a4eba05b | 5.69 | 429752320 | 55986894611 |
| 91a511ce | 5.62 | 430161920 | 55988442369 |

## Transport

For `Cubical/Homotopy/Group/Pi4S3/BrunerieExperiments.agda`, take
the first 326 lines and rename the module to match the scratch file.
Keep the Cubical library options. Output agreed on all 63 definitions.

| Revision | Wall s | Maximum RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: |
| a4eba05b | 10.66 | 607305728 | 89195642778 |
| f989905e | 8.93 | 605454336 | 89171793583 |
| f989905e | 8.95 | 606568448 | 89189338653 |
| a4eba05b | 9.14 | 606044160 | 89233118948 |

A broader variant regressed Join/Properties at line 342. With the
restricted rule at 25b37208 this control checks all 120 definitions in
reference mode. Three reduced positive examples and six mutations
changing the base, wall, extent or transport agree with Agda 2.8.0
in all four modes. The native suites passed 634 cases.

Instructions were nearly unchanged for both controls. Neither the
partial check nor the timings establish a coverage or speed increase.

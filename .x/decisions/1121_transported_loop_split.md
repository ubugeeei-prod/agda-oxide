# Observe transported paths when splitting a higher inductive type

A path application keeps its endpoints for conversion and avoids
opening a transport at an unused point. A split with a path branch
needs the actual point. For a saturated path transport at the newest
slot of a visible datatype, apply it there and feed the result to the
existing split. Keep the original argument for stuck calls. Leave
ordinary path applications, rewriting and syntax capture alone.

The [loop test](../../agda-oxide/semantics/elab/driver/elab_test.ml) maps a
circle to natural numbers and transports zero. Agda 2.8.0 with safe
double checking and all four modes accept the equation. Both reject
changing the base or the expected endpoint to one.

On f92da774, winding a transported circle generator gives positive
one. KleinBottle.Properties checks the winding of line1 at line 199,
then stops at line 202 on the winding of line2. Transport through the
remaining Glue family is open. No new module is counted.

## Cost of observing the family

Use the same source through the definition of walk. Add 256 fresh
definitions with type `(i : I) → code (walk i) ≡ code (walk i)` and
body `testN i _ = code (walk i)`. Agda accepts the control. Both Ag2O
builds check 261 definitions. Run `/usr/bin/time -lp ag2o check
--jobs 1 --diagnostics compact family.agda` in reference mode on Apple
Silicon. After warmup, [eight alternating pairs](../bench/history/2026_12_13_group_targets/loop.csv)
give these medians.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 6e13d52e | 0.04 | 0.02 | 20,357,120 | 236,891,631.5 |
| Observe at split | 0.04 | 0.025 | 20,512,768 | 274,585,984.5 |

Each observation performs more work. Retired instructions increased
by 15.9% on this control. The previous stuck application sufficed for
reflexivity but failed the equation with zero.

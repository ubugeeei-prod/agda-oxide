# Find the work between path inspections

In [the path input experiment](README.md) the remaining source
evaluations cost 1,020,775 ticks through the 140th inspection.
Use the same boundary to price their continuations, then look for
the larger gaps. The following measurements use one diagnostic
process. The extra instrumentation preserved every `owner15` row
including the fuel balance, the final marker and the `reuses` counts
of `mask140`. Use these results only to attribute steps.

## Work inside the selected openings

All 49,818 right openings returned and their comparisons completed.
None of the measured comparisons contained a nested selected opening.
All the path bodies applied a definition awaiting arguments. Forcing
the path and applying the remaining spine both used zero ticks in
these samples. Zero ticks can still mean nonzero processor work.

| Operation | Steps |
| --- | ---: |
| Evaluate a missed source | 1,020,775 |
| Read a saved source | 48,550 |
| Apply a projected source to the current point | 4,142,867 |
| Apply a general source to the current point | 2,904,396 |
| Remaining right opening work | 49,818 |
| Open the left closure | 99,636 |
| Compare the results | 11,779,316 |
| Total | 20,045,358 |

These operations cover 3.68% of the 544,290,288 module steps.
The total excludes enclosing comparisons. Look outside these
openings before specializing another path operation.

## Work after the last selected comparison

At each first opening, also read the fuel after the last selected
comparison of the preceding inspection. [The 139 intervals](intervals.csv)
account for 214,746,213 steps through each last comparison and
316,192,567 afterwards. The module spent 13,351,508 before entry 1.
An interval can cross inspection or declaration boundaries.

Two intervals spent 193,923,691 steps after their last selected
comparison. On a grid of 524,288 steps, 358 of the 369 sampled
stacks in those two tails included the call to
`engine.compare_partial_spine` for equal definition heads awaiting
arguments. Instrument this call directly. Clip each completed
comparison to the window and subtract the work already charged to
nested comparisons. Count only positive overlaps. No exclusive
cost was negative.

| After inspection | Tail steps | Solve successes | Solve exclusive steps | Inspect successes | Inspect exclusive steps |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 90 | 92,072,290 | 78 | 27,883 | 2,903,709 | 91,940,997 |
| 130 | 101,851,401 | 53 | 17,551 | 2,759,662 | 100,522,987 |

The two windows had no positive-cost false returns or Read returns
at this call site. Together the completed comparisons account for
192,509,418 steps, or 35.37% of the module prefix. This includes the
work of evaluating arguments during comparison.

In [the large comparisons](spines.csv) two level-18 `ΣPathP` calls
each used 20,646,656 inclusive steps, including 18,682,401 under
`toPathP`. The outer comparisons each cost only 633 exclusive steps.
The equal costs do not establish equal inputs or permission to
reuse a verdict. Measure repeated pairs inside the inspection and
check the solution, depth and replay requirements before deciding
whether to specialize the comparison.

## Reproduce

Apply [intervals.patch](intervals.patch) to the private `mask`
tree and repeat [the mask140 command](README.md#reproduce) with
one worker. Keep the 675 million allowance and the exact input
revision. The fuel windows and meta count are specific to this
prefix. The driver does not install any new optimization.

* In `phases16`, fields 0–5 give count, right, left, comparison,
  nested and exclusive comparison ticks. Offset 9 starts the same
  block for exceptions. The last field is the total after removing
  nesting. In `source15` use offsets 28–31 and 40–43 for the two
  definition groups. Each gives count, force, point and remainder.
* Join `last16` with `owner15` on the inspection number, skipping
  inspection 0. Each row ends at the next first opening. Take the
  two differences of the three balances for `intervals.csv`.
* Use `sample16` between the last and next balances of inspections
  90 and 130. Count each stack once if it contains the comparison
  call in `unify_conversion.ml`. The stack depth limit is 80.
* In `extras16` the first two blocks of 12 contain Solve, Read and
  Inspect groups in order. Each group records counts and exclusive
  steps for true then false. Offsets 30 and 31 are the two totals.
  Take `large16` for `spines.csv` at 100,000 exclusive or 10 million
  inclusive steps. Modes 0 and 2 denote Solve and Inspect. Windows
  0 and 1 follow inspections 90 and 130 respectively.

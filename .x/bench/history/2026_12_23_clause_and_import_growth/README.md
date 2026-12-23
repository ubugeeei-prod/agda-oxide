# Clauses and imports that grow with their number

Release builds of `7dd179dc` before and after two changes, on a 32-vCPU
testbox: [clauses](../../../decisions/3790_refined_clauses_by_position.md) and
[imports](../../../decisions/3791_replay_only_effects.md).

## Scaling

CPU seconds of one process, the lower of two runs, alternating between builds.

| Workload | Size | Before | After |
| --- | ---: | ---: | ---: |
| A function with a clause for each pair of constructors | 80 × 80 | 0.41 | 0.04 |
| | 160 × 160 | budget exhausted | 0.33 |
| Layers of modules that import all of the layer before | 40 × 40 | 0.49 | 0.08 |
| | 80 × 80 | 13.14 | 0.56 |
| Chain of imports | 1000 | 0.09 | 0.05 |

Peak memory of the largest layered project fell from 168 MB to 117 MB.

## Corpus

Two paired runs of 229 and 247 files, drawn at random from every project, gave
no difference in output on any file that finished under both builds. Callgrind
instruction counts of 12 files that looked slowest in the second run range
from −0.21% to +0.02%. The CPU time of that run, taken with 28 processes
at once, was 4.39% higher after the change, and two files passed the timeout
only before it. Timing those two and the ten files that slowed most again, six
at a time, gave no consistent difference except `Naturals/HCF.lagda`, at 0.45 s
and 0.48 s with 0.04% fewer instructions. `PaperJournal.lagda` in TypeTopology peaks at 1,386 MB
instead of 1,773 MB.

The first version added a pattern under each constructor that shares its name,
which multiplies with the depth: `Definition/Conversion/Lift.agda` in
`logrel_mltt` went from 567 MB to 4,974 MB. It now peaks at 566 MB, and a test
covers the shape.

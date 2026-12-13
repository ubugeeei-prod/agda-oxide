# Integer arithmetic and order instances

The [changes to operator parsing and termination](../../../decisions/1030_integer_paths.md)
admit Data.Int.Properties and Data.Int, followed by fast integers,
alternative representations, order instances and Data.Rationals.Base.

All [previous 423 roots](../2026_12_13_finite_indices/README.md)
passed together with three workers and byte-identical stdout.
For the [43 individual checks](targets.tsv), run
`agx check --jobs 1 --diagnostics compact --include <root> <root>/<file>`
on upstream Cubical f92da774. Exit 0 adds 36 roots. Six typing failures
exit 1, and Data.Fast.Int.Order exhausts the checking budget with exit 3.
Some successes took more than 30 seconds under concurrent load.
The total is a lower bound across checks, without a new timed sweep.

Agda 2.8.0 checked the [459 paths](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md) with
Checked157 and SHA-256
`f2e65d62c2719f8aaea7dffe3bf9646c442a6a76be0a5d9ac4ec4c36d708c4c5`.
Four evaluation modes agreed on six small positive examples and two
negative controls, the 171 pinned Cubical successes and all 103 agda2hs
roots.

## Focused mutations

Making every delimiter eligible to start a nested operator broke the
seven-operand tree assertion. Unconditionally discarding a path call
after visiting its arguments broke the structural descent test for an
interval pattern. After restoring both checks, 28 resolver cases,
46 termination cases and the termination differential test passed.

## Equal-output control

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and Functions.Morphism. Both builds
printed 52 and 10 definitions with identical output. Against 476f48a0
across [eight pairs](pairs.csv), median wall time changed from 690 to
705 ms, user time from 655 to 670 ms and peak RSS from 95,862,784 to
96,059,392 bytes. Other checks ran concurrently.

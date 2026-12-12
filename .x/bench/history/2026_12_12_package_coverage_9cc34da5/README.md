# Three pinned packages at 9cc34da5

The [combined report](results.json) uses one clean Darwin arm64 dev build
at `9cc34da51515c7d4e5cd6e94385f2f89ba2f117b`. Every root gets a fresh
`agx check` process, its package include paths, 30 seconds and 65,536 bytes
per output stream. Other verification ran concurrently. Use these results
to compare outcomes. Use separate paired runs to measure performance.

```sh
./x corpus --fixture standard_library --fixture cubical --fixture agda2hs \
  --jobs 8 --output .tools/packages
```

## Changes

| Package | Accepted | Rejected | Incomplete | Since 6812d41e | Cumulative gains |
| --- | ---: | ---: | ---: | --- | --- |
| [Standard library](standard_library.json) | 1,102 | 84 | 1 | [0](compare_standard_library.json) | [+16](cumulative_standard_library.json) |
| [Cubical](cubical.json) | 121 | 970 | 0 | [+1](compare_cubical.json) | [+13](cumulative_cubical.json) |
| [agda2hs](agda2hs.json) | 103 | 0 | 0 | [0](compare_agda2hs.json) | [+5](cumulative_agda2hs.json) |

All 1,325 previous successes passed. Three standard library successes
emitted warnings. Data.Rational.Solver reached the resource limit before
the deadline this time. The prior run timed out. The collector returned
a nonzero status for this one incomplete check.

Use `./x corpus compare NAME BEFORE .tools/packages` for each package.
The immediate baselines are the per-package subdirectories of
[6812d41e](../2026_12_12_package_coverage_6812d41e/README.md).
The project README also tracks cumulative gains since the
[five-package run](../2026_12_12_fixture_compatibility_c4bb382e/README.md)
for the two large libraries and the
[agda2hs run](../2026_12_12_branch_coverage_f1c96972/README.md#agda2hs)
at f1c96972. Each comparison verifies the recorded input pins and row
digests. Changes in diagnostic text alone leave the verdict unchanged.

[Neutral applications](../../../decisions/0829_neutral_map_scope.md)
let three standard library roots progress from line 222 to line 366
of Data.List.Relation.Binary.BagAndSetEquality. The remaining pattern
still needs a known type.

[Path notation binders](../../../decisions/0830_path_notation_binders.md)
allow Cubical.Data.Nat.Algebra to check all 162 definitions. Three
importers advance to the [square endpoint](../../../decisions/0705_square_endpoint_oracle.md)
that the ordinary and internal Agda checks disagree about.

[Upstream checks](upstream.md) compare the same pinned sources against
Agda 2.8.0. A successful import checks the module and its dependencies.
It gives no guarantee about matching elaborated terms or execution.

## Native tests

[CI](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/48978333234)
passed on x64 and arm64. The arm64 verification hashes matched the
checkout. CI counted 4,423 named cases and 138 modules with tests and
safe Agda specifications. Native refinement remains open. The separate
[instrumented run](coverage.json) covered 36,098 of 37,423 lines and
18,255 of 20,070 branch outcomes with zero skipped points.

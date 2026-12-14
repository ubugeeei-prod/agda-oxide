# Instance dispatch in reflected actions

On Darwin arm64 with OxCaml 5.4.0+ox, compare 84dbc21c with the change
in [decision 1265](../../../decisions/1265_tc_instances.md). Run
`/usr/bin/time -lp ag2o check --safe --jobs 1` with twelve occurrences
of the same input path per process. Use the default evaluator.
[Samples](samples.csv) are in execution order. Pair zero warms both
executables. Alternate order for nine measured pairs.

For the equal-output control use the `Choice` record, `choose` and
`pick` from the new metaprogram test in a safe, without-K module.
Change the enclosing anonymous module to take no parameters and
supply `true` directly to `choose`. Append the two lines
`f0 : ℕ → ℕ` and `f0 x = pick` for indices 0 through 249. All
processes printed identical results of 255 definitions per input.
This exercises 3,000 unblocked macro calls per process.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.25 | 0.26 |
| User seconds | 0.15 | 0.16 |
| System seconds | 0.09 | 0.09 |
| Maximum RSS bytes | 22,740,992 | 22,822,912 |

Wall and user time rose by one reporting interval and maximum RSS
by 81,920 bytes. The slowest patched run took 0.40 seconds.
The newly accepted input has no equal-output baseline.

Run `ag2o check --jobs 1 --diagnostics compact` once per
standard-library-meta root with each manifest include in order and
default limits. `Tactic.Assumption` changed from a withheld reflection
at 37:17 to five checked definitions. `Tactic.Intro` still fails on
`withReduceDefs` at 48:7. `Tactic.ReduceDec` stops in `Tactic.Constrs`
at 44:27 on a record type. Neither failure counts as coverage.

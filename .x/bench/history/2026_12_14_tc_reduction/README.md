# Reflected definition reduction settings

Compare 29079cd7 and [the change](../../../decisions/1273_tc_reduction.md)
on Darwin arm64 with OxCaml 5.4.0+ox.

Use the new metaprogram test's definitions of `seven`, `expect` and
`inspect` in a safe, without-K module. Keep the macro signature and
use `supply h = withNormalisation true (inspect (false , []) h)`.
For each index 0 through 249 add `f0 : ℕ → ℕ` and `f0 x = supply`
with the corresponding index. The explicit setting keeps this input
checkable on both revisions. Each process checks the same file twelve
times using `/usr/bin/time -lp ag2o check --safe --jobs 1` and the
default evaluator. All 20 outputs matched byte for byte, with 254
definitions per input and 3,000 macro calls per process.

[Samples](samples.csv) follow execution order. Pair zero warms both
executables. Nine measured pairs alternate order.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.25 | 0.26 |
| User seconds | 0.16 | 0.16 |
| System seconds | 0.09 | 0.09 |
| Maximum RSS bytes | 23,035,904 | 23,085,056 |

Wall time rose by one reporting interval and maximum RSS by 49,152
bytes. This measures dispatch overhead on existing operations.
The new operations have no accepted baseline.

Run `ag2o check --jobs 1 --diagnostics compact` on standard-library-meta's
`Tactic/Intro.agda` with one include for each manifest root in order.
At 48:7 the diagnostic changes from unsupported `withReduceDefs` to
inspection of a withheld reflection. The module remains outside coverage.

The next action matches the unreduced result of `inferType` on a hole.
An Agda 2.8.0 control checked a macro returning the constant function
seven for a reflected `pi` and the constant function three for a reflected
`def`. The signature `ℕ → ℕ` selected seven. The signature `Alias` with
`Alias = ℕ → ℕ` selected three. These expected types have the same
evaluated shape. Recovering the written type requires preserving its
origin through elaboration.

# Cubical checks with deferred transport

The [512 confirmed modules](../2026_12_13_two_sphere/checked.txt)
come from upstream Cubical f92da774. See the [Agda 2.8.0 importer
and standard library run](../2026_12_13_two_sphere/README.md).
The [last full census](../2026_12_13_package_coverage_014ef8eb/README.md#upstream-cubical)
covered all 1,257 files. Later runs focus on known successes and new candidates.

## Regression check

The replay at 817ed98c exhausted the step budget on Codata.Everything.
This was also reproducible on its own at f7c936e8. With
[deferred transport](../../../decisions/1055_path_demand.md)
the importer passed on its own in 57.67 s with peak RSS 361,381,888 bytes.
Other checks ran concurrently. The previous failure is not a timing baseline.

Run `agx check --jobs 1 --diagnostics compact --include ROOT` on
`ROOT/Cubical/Codata/Everything.agda`. For each of reference, native,
cached and projection, that check passed. Run the same command with
`--jobs 2` on HITs.S2.Properties and HITs.S2 together. Both files passed
with identical output across modes. Combining all three under
`--jobs 1` exhausted the shared invocation budget on the second file.
Parallel runs give each root its own budget. All four modes agreed with
Agda on the two positive and two negative two-sphere regressions.

## Equal-output control

Repeat the [alternating control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against f7c936e8. HITs.FiniteMultiset.Properties and HITs.S2.Base
gave identical output in [eight pairs](pairs.csv). Median instructions
fell 0.57% from 7.605 to 7.562 billion. Median peak RSS increased from
130,768,896 to 130,916,352 bytes. Median wall time went from 2.015 to
1.955 s and user time from 1.080 to 1.075 s under concurrent load.

## Pinned Cubical v0.9

The [pinned run](../2026_12_13_remainder/README.md#pinned-packages)
accepted 171 of 1,091 modules. Of the 920 failures, 747 first encounter
the [incorrect square corner](../../../decisions/0705_square_endpoint_oracle.md).
The other 173 first encounter `--lossy-unification`. Following imports
shows that 172 of those 173 also depend on Equiv.Properties. A
[diagnostic copy](../2026_12_13_package_coverage_37d1d3c3/README.md#where-the-option-refusals-lead)
confirmed the overlap. Passing the corrected corner does not guarantee
that a dependent module checks.

HITs.James.Inductive.Coherence is the exception. Agda accepts the
original and a copy without the option under ordinary library flags.
With the option removed, agx stops at line 486. Giving the helper a
dependent signature and supplying four arguments explicitly lets both
checkers accept all 51 definitions. No modified file counts toward coverage.

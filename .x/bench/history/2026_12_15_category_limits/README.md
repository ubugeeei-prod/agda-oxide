# Resource limits on original category theory modules

This is a diagnostic sample at b1e88daf. These checks add no paths
to the [482 verified modules](../2026_12_15_local_builders/README.md).
The 16 inputs are a subset of the 20 remaining at that checkpoint.
Twelve consumed the default budget and four were stopped manually
under high memory or CPU use. Neither outcome is a typing verdict.

Use the pinned OxCaml compiler and run each original file in its own
process. Paths in the table omit the Categories prefix and .agda suffix.

```sh
g=.x/fixtures/git
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact \
  --include "$g/agda_categories/src" --include "$g/standard_library/src" \
  "$g/agda_categories/src/Categories/$path.agda"
```

Agda 2.8.0 accepted a separate driver importing all 16 roots in table
order. In clean exports of the categories and standard library pins
under c and s, run
`agda --no-libraries --warning=noUnsupportedIndexedMatch -i c/src -i s/src -i . other_categories.agda`.
The host also ran builds and other checks. Times describe the
individual observations and include contention.

| Module | Result | Elapsed s | User s | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| Adjoint/AFT | Budget | 111.00 | 86.24 | 14798831616 |
| Category/Cocomplete/Properties | Budget | 88.09 | 83.15 | 14913470464 |
| Category/Complete/Properties | Budget | 86.58 | 81.20 | 14833631232 |
| Category/Complete/Properties/SolutionSet | Budget | 87.83 | 78.56 | 14556823552 |
| Category/Construction/Grothendieck | Budget | 28.06 | 26.92 | 1367605248 |
| Category/Construction/Properties/Functors | Budget | 73.70 | 72.02 | 14830534656 |
| Category/Construction/Properties/Presheaves | Budget | 89.91 | 84.70 | 16159129600 |
| Category/Construction/Properties/Presheaves/Complete | Budget | 81.30 | 78.47 | 14803828736 |
| Category/Construction/SymmetricMonoidalFunctors | Stopped | 209.07 | 202.42 | 29601759232 |
| Category/Monoidal/Construction/Kleisli/CounitalCopy | Stopped | 315.14 | 268.11 | 11299536896 |
| Category/Restriction/Construction/Kleisli | Stopped | 299.69 | 215.28 | 10988683264 |
| Diagram/Colimit/Lan | Budget | 122.78 | 44.52 | 910999552 |
| Diagram/End/Fubini | Budget | 80.34 | 71.43 | 7482032128 |
| Diagram/End/Parameterized | Budget | 70.38 | 67.63 | 7355138048 |
| Diagram/Limit/Ran | Budget | 36.72 | 36.50 | 856735744 |
| Functor/Monoidal/PointwiseTensor | Stopped | 168.34 | 163.37 | 20885192704 |

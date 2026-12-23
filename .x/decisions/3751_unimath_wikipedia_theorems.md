# Check the Wikipedia list of theorems in agda-unimath

The pinned Wikipedia list imports results from across the library.
All 38 open imports must elaborate even though this root declares
no definitions of its own. The release build at ce5143f15 passed
the file in all four modes at the normal budgets.

Agda [accepted the root](3750_unimath_literature_timeouts.md) after
the original audit timed out. Keep the same denominator. The
literature index also imports OEIS, which depends on Pisano periods.
The latter still exhausts the step budget at 177:9 on this build.
Leave both importers and the dependency open.

See the [replay and cumulative inventory](../bench/history/2026_12_23_unimath_wikipedia_theorems/README.md).

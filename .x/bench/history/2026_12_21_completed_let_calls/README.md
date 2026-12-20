# Keep completed calls in inferred let signatures

The [change](../../../decisions/2915_completed_let_calls.md) was measured against
9063995c6 on the pinned logrel-MLTT file
`Definition/Conversion/EqRelInstance.agda`. Both release builds checked
137 definitions in reference mode with one job and the original
logrel-MLTT and standard library include directories.
In the [ABBA runs](controls.tsv), mean user time fell from 55.915 to
43.675 seconds and maximum RSS from 4,563,025,920 to 3,913,891,840
bytes. Retired instructions fell from about 540 to 419 billion.
This file was already counted. Five other files remain unverified.

On the safe depth-14 tree example from the binder regression, the
lowest successful per-module step limit fell from 32,919 to 540.
One less failed in each build. At 539 the new limiting module was
`Agda.Builtin.Nat`. The regression checks all four modes at 3,000
steps and also checks the error cases.

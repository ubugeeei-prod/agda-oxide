# Wait for the hidden telescope of a local function

When checking `λ f → take (f {_})`, a later operand may determine that
`f` accepts two hidden arguments. Refining the unknown local type to one
hidden Pi left a partial application in the body. The resulting solution
failed its type check in Equality's `Function-universe.agda` at line 4714.

Use the existing postponed expression obligation for a local identifier
applied to a single hidden underscore when its type is flexible. Retain
the expected type and context. Replay through the application checker
once the head type is known, or on the forced pass. This preserves checks
on hiding, the inferred arguments and the type of the solution.

Agda 2.8.0 with `--double-check` accepts the two-hidden-argument example
and its reflexivity proof. Both checkers reject an explicit function in
that position. The pinned module now checks with default limits.
The control's mean user CPU increased from 0.8175 to 0.8225 seconds.
The samples overlap and do not establish a speedup.

See the [control measurements](../bench/history/2026_12_19_local_hidden_telescope/README.md).

# Apply solved bundle projections with their evidence

With lossy unification, checking a witness can solve a function hole
with `run ?bundle`. Forcing it before applying the next unknown argument
exposes just the first projection. The equality supplied next then
constrains the function but leaves its evidence unresolved.

Open one solution before applying a flexible argument. Retain a completed
call only if its last input is the same unsolved meta whose first
projection the call returned. The evaluator still applies the reduct,
and ordinary conversion must solve the arguments. Keep cached instances,
cubical evaluation, operand capture and rewriting on their existing paths.

Agda 2.8.0 with `--double-check` accepted the direct example. It rejected
the reversed endpoints, missing evidence and ordinary unification cases.
The release checker previously left a hole on the positive case. The
indexed list example in TypeTopology still needs separate investigation.

See the [control measurements](../bench/history/2026_12_22_solved_bundle_applications/README.md).

# Infer blocked arguments through a solved projection

In UnivariatePolyHIT, checking a dependent pair path leaves three arguments
of addition to infer. The first projection was evaluated before the pair
metavariable was assigned. Its remembered head still names the projection,
so it cannot align with the blocked addition on the other side.

For lossy inference only, expose the solution of that projected metavariable
once, in either orientation. Require a blocked application with its original
head opposite a distinct remembered call, and require the exposed field to
remember that exact application head. Do not force the field further. Leave
operand capture and rewriting alone. The existing call trial checks the
arguments and rolls back failure. Conversion retains both original inputs.

The reduced pair path failed with an unsolved metavariable before this change.
Agda 2.8.0 and all four local evaluators accept the inferred path and reject
swapped arguments. Without lossy inference they require explicit arguments.
The variable example takes 1,131 steps, with Resource at 1,130 in every mode.
The release core, elaboration and upstream fixture suites passed 3,168 cases.
A separate constant example with both record endpoints supplied explicitly
still loses the addition head before inference. Agda accepts it. This change
does not attempt to reconstruct erased call information from a literal.

See the [original root and paired controls](../bench/history/2026_12_17_projected_calls/README.md).

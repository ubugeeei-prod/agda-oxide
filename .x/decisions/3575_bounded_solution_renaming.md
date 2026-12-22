# Rename a long solution within a budget before sharing it

Equality's `Modality/Basics` was recorded as checked at `737132704` and
later exhausted its budget. A bisection over the implementation commits
found `aa0d2bf28`, which reads long blocked applications back through the
[shared solution reader](3421_blocked_solution_readback.md). That reader
unfolds calls. Later comparisons then cannot decide the calls by their
arguments. [Decision 3491](3491_rigid_solution_calls.md) restored the
renamer for rigid heads, but not for applications blocked by a
metavariable.

Requiring a repeated argument for those as well restored Basics, but
Church truncation exhausted its budget again. Instead, try the renamer
first and use the shared reader when the attempt exceeds 2^20 steps.
The steps of an abandoned attempt stay charged. A scope failure is
final, because both readers check the same scope.

Renaming a finished value spends no steps, even where it expands a shared
subterm repeatedly. Count the nodes of the expansion first and skip the
attempt above 2^16. The count forces nothing and stops at the limit. It
counts a call's arguments only, since the renamer already bounds the image.
The tests cover a proof whose expansion has 2^60 leaves, the exact limit,
the charged steps and the scope failure.

Cubical readback, operand capture, lossy inference and rewriting keep
their previous paths. `unify_solutions.agda` proves that choosing between
two sound readers is sound. It does not verify the OCaml readers.

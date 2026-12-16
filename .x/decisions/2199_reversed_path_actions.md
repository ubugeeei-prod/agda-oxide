# Retry a blocked action on a reversed path

Cubical Mini's transport proof applies a function obtained from a
reversed path. Instance search can resolve the reversal first while a
postponed equation still relates the resulting family to the original.
Until that equation runs, the outer application cannot tell which
function action to use.

After ordinary instance resolution fails to expose an explicit
argument's binder, check for a pending instance and a postponed
equation in Cubical mode. Require the preceding argument to be a
path application with exactly six operands, identified by its builtin.
Inspect at most six applications without allocating a spine.

Retry the ordinary equations once at this point. Reconsider the
instance index only after the solved count advances. Continue only
when the blocking index has actually been solved. This keeps missing
or ambiguous actions and wrong endpoint types on the error path.

The accompanying specification proves that an indexed function
commutes with transport in either direction in a model using
propositional equality. It does not model Cubical conversion or
prove the search algorithm.

[Verification and costs](../bench/history/2026_12_16_reversed_path_actions/README.md)

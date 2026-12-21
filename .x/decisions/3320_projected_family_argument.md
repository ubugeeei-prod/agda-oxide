# Check both arguments of a projected field before pruning

In a section of dependent composition, Equality's Modality.Basics
requires the result family C to satisfy C M A (M.η A x) = M.◯ A.
The receiver M occurs on the right, but the application also
depends on a fresh x. Looking only at M kept the argument and
left the opaque signature unfinished.

Route a rigid receiver with one projection followed by exactly two
applications through the existing scope traversal. Keep the same
restriction and retry. The original equality must still hold.
The tests exercise both orientations and keep an argument whose
inputs are in scope. A projection of the metavariable itself is
still a barrier as in [2873](2873_projected_spines.md).

The reduced opaque signature checks with Agda 2.8.0 and the
updated checker. Before this change it reports a missing signature.
The pinned module now checks in all four modes. The remaining
modules that import it need independent checks.

See the [control measurements](../bench/history/2026_12_21_projected_family_argument/README.md).

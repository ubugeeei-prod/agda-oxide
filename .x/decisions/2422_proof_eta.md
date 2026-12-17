# Prune before eta inserts an erased proof argument

Calf.Phase.Open uses an inferred binary operation for congruence.
Each side supplies two of four variables already captured by the
metavariable. Each equation can discard the two unused captures, leaving
a pattern after both have been considered.

Eta comparison of an irrelevant lambda adds an erased argument. At
that point the spine no longer consists of variables, so the existing
pruning step cannot see the repeated arguments. Run it before opening
the lambda in solving mode outside path checking. Keep the usual eta
comparison, scope checks, frozen goals and erased argument. The more
general strategy of assigning an entire lambda first was unnecessary.

Agda 2.8.0 with --double-check and the native test agree on congruence
and reject the swapped second pair. Calf.Phase.Open checks 59 definitions
in all four evaluator modes. The [measurements](../bench/history/2026_12_18_proof_eta/README.md)
compare already supported Calf checks.

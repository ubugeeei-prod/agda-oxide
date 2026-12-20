# Infer the next endpoint after a dependent split

A first equality can fix the fourth field of a nested pair. A
second equality may then need an implicit endpoint projected from
the remaining tail. Supplying only the first two fields loses it.

Keep three free heads and the tail for fresh typed metas when the
fourth head copies an earlier bound variable. Require exact paths
on one receiver and the same relevant eta pair throughout. Keep
the four-projection bound. Move the pair checks to a private
context helper and return an explicit optional tail on failure.

Agda 2.8.0 with `--safe --without-K --double-check` and the checker
accept the two successive splits and reject reversing the goal.
Graded Type Theory's `Substitution/Introductions/Universe.agda`
now checks 2,570 definitions in reference mode. Which introductions
can reuse this proof?

See the [control measurements](../bench/history/2026_12_21_successive_pair_indices/README.md).

# 2885. Reuse retained call comparisons inside one equation

In the identity law of Homology, different record fields repeatedly
compare the same two applications of the image predicate. A successful
comparison in solving mode can be expensive even when it changes no
solutions. A trace of the composition and identity laws found 492
repetitions at `isInIm` and 16 at `e`.

Keep up to eight ordered pairs during one Cubical lossy equation. Use
the [transport comparison](../../agda-oxide/semantics/core/unify/unify_transport.ml)
graph probe on both spines and both images. Reuse its budgets and depth
accounting, keeping retry inspections in a separate table. Only solving
comparisons at the entry solution state are eligible. Admit a pair after
65,536 steps without an assignment, rollback, new meta, argument depth
read or change to the postponed list. Restore the enclosing table on
success and exceptions.

Tests vary the inputs, images, direction, binder level, comparison mode
and origin. They check failed and effectful comparisons, nested scope
restoration and eviction. How can comparisons between different
presentations of the same quotient map be shortened? See the
[measurements](../bench/history/2026_12_20_cubical_homology_calls/README.md).

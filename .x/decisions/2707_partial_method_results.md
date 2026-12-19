# 2707. Partial methods in solved macro results

An instance method in Cubical Mini returns a partially applied proof.
Its natural number argument selects a branch which still needs two
arguments. The evaluator leaves a named call at that binder.

During inline constructor detection, follow the same solved instance
aliases as before. Accept a named function application with a checked
tree, no builtin or rewrite rules, at most 32 application arguments
and a remaining function domain. A blocked split, an unresolved head
and a computed inline record still take the conservative path.

Agda 2.8.0 and the checker accept a method selecting red on the
successor branch and reject a proof identifying the result with blue.
The last three automation examples in Structures.n-Type exercise
erasure, a partially applied method and a variable level.
See the [measurements](../bench/history/2026_12_19_cubical_mini_n_type/README.md).

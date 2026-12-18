# Wait for the domain of a pointwise pair

At line 265 of Cubical Mini's Foundations.HLevel.Closure the lambda
supplied to the equivalence of dependent pairs uses a path action.
The binder's type is still open. An explicit annotation in a scratch
copy made the action check. The [section rule](2584_pair_sections.md)
applies to a different expression.

Use the [pointwise path rule](2233_pointwise_path_domains.md) for
a lambda returning a builtin dependent pair as well. Instance lookup
must wait until the binder can supply its fields. Keep the checks
on the unannotated binder, open domain and application body, and
check the entire lambda in the original scope.

Agda 2.8.0 and the checker accepted the pair-valued action and
rejected a natural number at the Boolean input. All 350 unification,
140 metavariable, 127 instance and 152 expression cases and the
level differential passed. The original file and two dependents
now check. Fibrewise and Reasoning remain open.

See the [new checks and controls](../bench/history/2026_12_19_cubical_mini_closure/README.md).

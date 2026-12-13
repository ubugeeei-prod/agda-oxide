# 1073. Share repeated comparisons without a path builtin

The conversion scope originally cached open interval lines. It now
also bounds reuse of captured environments, lambda pair inspections
and argument variance. A Path builtin is unnecessary for those
operations. In agda-unimath's foundation.truncations the same large
functions occurred repeatedly in partially applied terms. With a
100 million step budget, 1,153 of 2,253 main-thread stack samples
included compare_partial_spine and 703 included unify_lambdas.
These samples overlap and measure time, not step counts.

Open the existing scope for ordinary equations as well. Context.eval
continues to require the path builtin before opening an operand
scope. Keep rewriting and syntax capture exclusions, solution
generation checks, bounded tables and depth checks. Clear the scope
on normal return and exceptions. Keep the existing charges for
looking up and comparing captured graphs.

Exercise a large prefix followed by equal copies of a lambda pair
with and without a path builtin in all four evaluators. Change a
captured leaf to ensure a failed comparison remains observable.
The [paired measurements](../bench/history/2026_12_13_non_cubical_conversion/README.md)
use identical outputs and the same explicit budget on both builds.
A separate run uses the unchanged default budget.

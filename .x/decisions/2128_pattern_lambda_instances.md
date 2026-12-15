# 2128. Check pattern lambda instances in their enclosing declaration

Agda Core `Checkers.Converter` first stopped at an equality continuation
with `return` in its branch. The enclosing application still had to
determine which monad to use. When a nested pattern lambda outside
signature generalization has an open result, check coverage immediately
and leave the remaining obligations to its enclosing declaration.
Each step through the function type consumes the existing work budget.

The last conversion clause splits a `Fuel` instance. Once the split
turns the scrutinee into a constructor, instance search should see the
constructor's instance field. Retain the original value only if the
pattern also names it. A nullary constructor no longer supplies its
own consumed argument.

In an ambiguity mutation, two separately defined methods were
convertible after a trial specialized an unknown class argument.
After rollback, the common goal did not yet support that comparison.
Wait for rigid arguments before collapsing distinct applied solutions.
Still compare identical applied terms, including a direct alias.

Agda 2.8.0 with `--no-libraries --double-check` and Ag2O agree on
single and multi-argument pattern lambdas, aliased methods, and
equal constructor witnesses. Both reject unfilled holes, wrong
branches, unresolved distinct methods, an ambiguous as-pattern and
an attempted use of a consumed nullary constructor. Giving the method
an explicit family makes the duplicate-method example check.

[Original root and equivalent control](../bench/history/2026_12_16_pattern_lambda_instances/README.md)

# Bind aliases in let patterns before grouping clauses

A local as-pattern has no function head. Grouping it with an adjacent
definition failed before pattern checking. End the group at the alias
and use the same immediate binding path as a literal record pattern.
The existing visitor binds the original scrutinee, checks the subpattern
and exposes the projections. It checks duplicate names within the same
pattern. The change is scoped to local let declarations.

Agda 2.8.0 and the release checker both accept an alias on a pair after
a preceding let and reject the alias repeated as the first component.
The regression cases use a named record field and compute the sum of a
bound component and a projection of the alias. The binder, expression,
declaration and elaboration suites passed with their differential tests.

The [release control](../bench/history/2026_12_19_let_pattern_aliases/README.md)
covers declaration grouping with local bindings. The motivating input
is the do block in agda-unimath's addition of lower Dedekind reals.
Its full package check is independent of this syntax regression.

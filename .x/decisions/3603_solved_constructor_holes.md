# Reduce solved reflection holes to nullary constructors

The extra reflexivity check in Equality's by tactic reduces a goal
immediately after unification. A solved goal can expose a nullary
constructor without normalizing any argument. Require a checked meta
from this run, a solution, unrestricted reduction, no rewrite rules,
an empty constructor spine and zero declared fields. Reflect it against
the expected type. Leave constructors with fields and remaining blocked
terms to the existing handling.

The test solves a Bool hole and inspects the constructor. Agda 2.8.0
with double checking and all four release evaluators accept true and
report the macro's own error for false. The pinned Propositional module
now gets past line 133 and stops at line 136 on a goal with a clause
argument. The file remains uncredited.

See the [control measurements](../bench/history/2026_12_22_solved_constructor_holes/README.md).

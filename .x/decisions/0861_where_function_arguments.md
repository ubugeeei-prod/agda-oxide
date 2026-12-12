# Use the enclosing application to infer local function arguments

At `938314be`, `Cubical.Foundations.Cubes.HLevels` stopped at
126:5. The proof passes `d` to `JCube` and declares `d : _` in a
where block. The argument type of `JCube` determines the type of
`d`. agx retried the pattern in `d a` before checking that use.

Let the enclosing expression constrain outstanding local functions
before the final clause retry. Keep the earlier check for projected
definitions and face systems in Cubical mode. Both paths use the same
saved result so the expression runs once. Retry each postponed clause
in its original scope. The ordinary missing-definition, termination
and final metavariable checks still run.

The same issue occurs for ordinary function arguments. Allow the
existing postponement for local functions with an unknown telescope
outside Cubical mode as well. A known type still determines immediately
how many arguments a definition accepts.

Agda 2.8.0 and all four agx evaluators accept the unmodified Cubical
roots Cubes.HLevels and Cubes when checked individually. agx reports
15 and 42 definitions respectively. Passing Cubes and then Cubes.HLevels
to one single-job invocation exhausts the shared default budget on
the second input. The resource limit is unchanged.

The new example in `declarations.agda` uses an implicitly typed local
function and proves the computation of its enclosing application.
The baseline rejects its argument. Agda with double checking and
agx now accept the file. The source tests cover ordinary clauses,
wrong arity, an ill-typed or unresolved body, a missing use, a later
name outside the original scope, non-decreasing recursion and each
incorrect endpoint of a local path. See the
[paired measurements](../bench/history/2026_12_12_where_function_arguments/README.md).

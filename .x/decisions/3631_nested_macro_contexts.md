# Read module parameters from macros inside arguments

When a macro occurs inside an argument, its goal can differ from
the result of the enclosing clause. For example, a macro filling a
natural number can feed a function returning a Boolean. The module
parameters are still in scope.

For a module parameter, check that the call is within the clause
body and that the original environment, direct slots and registered
module prefix agree. Continue checking the written domain against the
actual type in the truncated context. The ordinary argument case still
requires the initial goal and the start of the clause body.

Agda 2.8.0 with double checking and all four release evaluators agree
on the preceding variable's index both with and without an additional
clause argument. Shifting the index by one fails in both cases.
The parametrised equality tests now get past the first equational
step at 89:29. Record coverage separately after the four-mode replay.
The native check passed 8,818 tests and 476 safe specifications.

See the [control measurements](../bench/history/2026_12_23_nested_macro_contexts/README.md).

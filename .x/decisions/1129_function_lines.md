# Infer the edges of a square of functions

The [free functor](1128_fixed_parameter_indices.md) needs four
implicit edges in the application of Square→compPath on line 290.
The supplied square is reversed in its first dimension. Writing out
the two opposite edges lets the original checker finish. Removing
the last argument of the lambda suffices in a small example but
still leaves an implicit argument open in the library.

When comparing a blocked path application against a lambda, function
eta introduces a fresh argument after the interval. This can hide
the equation that determines the edge. Try ordinary path assignment
before eta if the interval is the newest variable and the path itself
is flexible. Require an explicit, relevant, unerased function at the
point and a matching binder. Exclude operand capture and rewriting.
The existing trial abstracts the candidate, checks both endpoints
and rolls back if a constraint remains. If it fails, keep the usual
extensional comparison.

The [reversed line test](../../agda-oxide/semantics/elab/constraints/metas_test.ml)
needs the edge from `g` to `f` given a path from `f` to `g`.
Agda 2.8.0 and Ag2O reject either incorrect endpoint. The baseline
leaves the valid case unsolved. Inferring the same edge when both
sides have already applied the fresh variable remains open.

See the [source and timing results](../bench/history/2026_12_13_function_lines/README.md).

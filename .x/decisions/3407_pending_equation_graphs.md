# Compare deferred calls in completed equation graphs

When a record appears several times in a solving walk, its fields
can contain distinct deferred applications of one completed function.
The previous graph comparison rejected these nodes even when their
original arguments matched. That forced a new comparison of every
image under the record.

For a completed equation, compare a pending application's callee
and entire original spine within the existing graph budget. Require
a completed global. The evaluator's cached reduct is specific to a
generation and does not identify the call. Keep the checks on both
sides of the equation. Walk closure environments using the same
bounded operand traversal as constructor fields, charging each step
before observing the operands.

The regression uses fresh pending cells, changes an argument or the
callee, and checks that an unfinished definition cannot match.
The reference checker now finishes 1,691 definitions in Equality's
`Erased/Level-2` with the existing budget.

See the [control measurements](../bench/history/2026_12_21_pending_equation_graphs/README.md).

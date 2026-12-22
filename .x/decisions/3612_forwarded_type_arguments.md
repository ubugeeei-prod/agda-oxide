# Follow solved projections before rebasing quoted arguments

A helper can infer its hidden type argument from a value supplied
by a macro. The inferred term can mention every local binding even
when its solution selects just one of them. Rebasing all those
bindings lost the caller's written type if any unused one had no
captured syntax.

Follow a closed solution consisting of exactly as many lambdas as
arguments followed by one bound variable. Select the corresponding
variable argument before rebasing the quotation. Leave recorded
unquote solutions, partial applications and other bodies alone.
Move the tactic type builder beside the builtin kit, which Quotation
already includes, to preserve its public name and the file limit.

The test passes a type alias for Nat through an explicit macro
argument and an implicit helper argument. Agda 2.8.0 with double
checking and all four release modes expose the alias to quoteTC
and report the requested error for Nat. Before this change both
cases withheld the type. The pinned Propositional example still
stops at 160:18. How can we retain the syntax of a type inferred
from a lambda? No file is credited.

See the [control measurements](../bench/history/2026_12_23_forwarded_type_arguments/README.md).

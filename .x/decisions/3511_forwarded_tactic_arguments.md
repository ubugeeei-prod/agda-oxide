# Keep checked arguments when a tactic calls a quotation helper

A named tactic that calls a helper can pass two convertible
arguments with distinct syntax. Preserve the caller's arguments
through one fully supplied sequence of plain binders when a first
computation under an application captures an operand. Require a
captured binding in the caller's environment. Match at most 64
arguments and look back at most 64 cells. Use the existing bounded
operand window, the same right-to-left argument order and fresh
binding cells for the helper. Keep the ordinary evaluator for
partial applications, sealed definitions, active rewriting and
demand evaluation.

A broader trial also captured top-level generators before their
result constrained the quotation. This broke inferred universes,
generated projection clauses and Cubical's Path module. The scoped
rule passes both targeted suites and checks Path's 85 definitions.
Agda 2.8.0 with double checking and all four release modes accept
12 and reject 22 for the nested version of the
[alias test](3509_partial_tactic_aliases.md). What other inputs
are missing from the Rewrite tactic's reflected terms?

See the [control measurements](../bench/history/2026_12_22_forwarded_tactic_arguments/README.md).

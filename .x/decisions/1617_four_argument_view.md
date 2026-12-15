# Recognize the last four arguments in source order

Several consumers need a fixed suffix of a left-associated application.
They have to distinguish a partial call, an exact global call and a larger
call. A local variant carries the residual head and four original terms.
Matching a definition in the head enforces exact arity. This preserves
projections and makes no traversal of operands. The numeral projection
rule now names the recognizer and keeps the literal position explicit.

An OxCaml probe with a local tuple under or_null made the elements local
too. Global fields in Applied4 allow each operand to escape independently.
The outer view stays local and the compiler checks zero heap allocation.
The existing spine_view still handles variable arity.

The term cases cover lengths zero through five, a projection, a variable
head, argument order and physical sharing. All 31 term cases passed, with
the same 140 evaluation and 252 unification cases as before.

[Native samples](../bench/history/2026_12_15_application_spines/README.md)

The evaluator now names the path prefix and separates a captured
variable at the fresh point from the general application rule. The
primitive check for ordinary evaluation still uses the declaration,
while path capture additionally requires the configured eliminator.
Short and overapplied wrappers retain their original family.

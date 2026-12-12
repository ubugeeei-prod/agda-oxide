# Substitute lifted let values in quotation

Agda 2.8.0 quotes `let x = 1 in x` as a literal. The checker at
`8afeb129` instead exposed the private name created by lifting the let.
Both `quoteTerm` and `quoteTC` could prove that the result was a definition.

Use the session's let registry to select the definitions to substitute.
Consume the captured arguments of a linear Bind/Body tree in de Bruijn
order, shifting each replacement under local binders. Apply surplus
arguments to a returned lambda, leaving the rest of the right-hand side
as syntax. This preserves the distinction between `1 + 2` and `3` and
keeps normal definitions, including INLINE definitions, visible by name.
For open TC operands do this before resolving lexical cells. The tactic
hole can occur in the lifted argument list even when the value ignores it.

The same variable traversal handles lexical rebasing, substitution and
shifting. It charges visits and observes the core depth limit. Expanding a
chain that doubles its predecessor can still take exponential work in the
source length. A regression checks that three links succeed and eighteen
stop with a resource diagnostic under a 100,000-step budget. This change
does not raise either limit.

Six reduced safe modules under `--without-K` now agree with Agda 2.8.0.
Both literal tests pass, both claims that the literal is a definition fail,
and two incorrect variable and alias claims fail. All six verdicts differed
before the change. The quotation and metaprogram suites also exercise
capture under a lambda, a typed function application, the original
addition syntax, and an unused tactic capture.

Quotation still withholds a partially applied Bind tree because it lacks
the original parameter names. Agda distinguishes a reflected lambda
binding `x` from one binding `z`. Pattern splits are likewise unsupported.
Preserving source binders for these cases remains open.

See the [paired control](../bench/history/2026_12_13_quoted_let_values/README.md)
for the cost of substituting the value.

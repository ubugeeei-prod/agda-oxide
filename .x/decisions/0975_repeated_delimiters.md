# Leave a delimiter for the enclosing operator

The middle hole of a non-associative ternary operator can contain
the same operator. Agda 2.8.0 double-checked a Boolean example with
`x ∙∙ y ∙∙ z = y` where the five-operand expression reduces to the
third operand. In Cubical.Functions.Morphism, the two occurrences of
this form previously needed parentheses around the middle three terms.

On a retry, a nested operator can start on a delimiter awaited by
the surrounding expression. Reject that candidate when it consumes
the entire input. The enclosing operator still needs a delimiter.
Keep the existing candidate order, precedence checks and step limit.
The [resolver tests](../../lib/mixfix/mixfix_test.ml) check the exact
tree, an incomplete chain, distinct nested operators, non-associative
binary operators and bounded backtracking.

Agda and all four agx evaluators accepted the original ten definitions
and the Boolean example. [Paired measurements](../bench/history/2026_12_13_repeated_delimiters/README.md)
use the parenthesized form on both builds.

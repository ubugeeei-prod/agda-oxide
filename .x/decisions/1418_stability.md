# Require a complete expression on the delimiter retry

The type in [Stability.Primitive](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Typed/Stability/Primitive.agda#L109)
has the shape `g ⊢ a ≡ b × x ∷ t ∈ d`. The longest judgement notation,
`_⊢_≡_∷_`, can take the colon and leave the membership delimiter
unconsumed. The other judgement `_⊢_≡_` lets the product take
`x ∷ t ∈ d` as its right operand.

Keep the initial precedence pass. When the existing collision retry
chooses an operator for the expression starting at token zero, reject
a candidate whose entire continuation leaves a suffix. This permits
the next existing alternative to run. An expression inside a hole
can stop at the enclosing delimiter. There is no new retry pass or
step allowance. Root status is determined by the start position already
used in the memoization key.

[Tree tests](../../lib/mixfix/mixfix_test.ml) select both judgement
forms, preserve a nested close and reject a missing operand. The
[measurements](../bench/history/2026_12_15_stability/README.md) use
the pinned package. More general ambiguity between complete parses
remains outside this rule.

# The interval operations reduce at endpoints without changing values

[Decision 0496](0496_cubical_interval_kernel.md) adds the De Morgan
operations of the cubical interval to the evaluator.
`Eval.interval_connection` and `Eval.interval_negation` mirror upstream's
`primIMin'`, `primIMax'`, and `primINeg'`. A connection returns its
absorbing element, or its other operand, when one operand is an endpoint;
the left operand is looked at first. Negation swaps `i0` and `i1`,
cancels a double negation, and moves inwards through ∧ and ∨ by De
Morgan's laws. Anything else stays an application.

Module `IntervalReductions` of
[`eval.agda`](../../agda-oxide/semantics/core/eval/eval.agda) reads
expressions in the four-element De Morgan algebra, as `IntervalConversion`
does in [0498](0498_interval_conversion.md). That algebra generates the
variety of De Morgan algebras (Kalman, 1958). This record cites that fact
and does not prove it. The module proves:

- `min-sound`, `max-sound`, and `negate-sound`: each reduction step has
  the value of the operation it replaces, under every valuation. So the
  reductions preserve the denotation in the free De Morgan algebra.
- `no-endpoint`: an expression without `i0` or `i1` has the value a when
  every atom has the value a. So it is not equal to `i0` or `i1` under
  every valuation. The value a plays the role of ½ in the three-element
  Kleene algebra that the cubical lane suggested.
- Evaluated: `i ∧ i1` reduces to `i`, `i ∨ i1` to `i1`, and `~ (i ∧ j)` to
  `~ i ∨ ~ j`.

The model omits metavariables, blocking, and how operands are forced. It
is a specification proof about the reductions, not a refinement proof of
`eval.ml`.

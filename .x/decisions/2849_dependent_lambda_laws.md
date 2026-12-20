# Check pattern lambda laws with the enclosing definition

In a dependent record, checking a pattern lambda for a law can precede
the operation whose value determines the proof argument. In Equality's
`Functor`, the proof of the right inverse needs the pending `from` field.
In the regression, the last field fixes both the input type and its
element, allowing the operation to reduce at that element. The old
checker reported an unsolved argument at `prove zero _`.

When checking a nested helper in a body, inspect the final result for
open metas even under a rigid head. Use the existing solution check to
respect kept variables. Check the patterns and coverage immediately.
Leave the branch metas in the enclosing definition's range so it retries
conversion and requires all solutions before completion. Keep the
signature rules unchanged.

Agda 2.8.0 with double checking and the release checker accept the
regression and reject both a wrong numeral and a separate undetermined
argument. All 98 declaration cases passed. All four modes agreed on
Functor (955 definitions) and Adjunction (445).

See the [control measurements](../bench/history/2026_12_20_dependent_lambda_laws/README.md).

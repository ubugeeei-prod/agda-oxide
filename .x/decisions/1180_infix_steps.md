# Leave a shared infix for a reasoning step

In agda-unimath's `order-theory/join-semilattices.lagda.md` at
507:15 a local `_≤_` shares its first part with the syntax
`u ≤ z by v` from an applied module. The chain prefix binds at
level 1 and the left-associative step at 0. The private `_≤_` and
`_∨_` both have default non-associative level 20.

For `start x ≤ x ∨ y by p` the short comparison inside `start_`
could consume `x ≤ x` and leave `∨`. At equal precedence this
comparison cannot take another infix. The enclosing expression
can only continue at the current floor or below, so it cannot
use the remaining `∨` either. When `_∨_` is looser than the
comparison it can extend that comparison and strand `by` instead.

[Mixfix resolution](../../lib/mixfix/mixfix.ml) now checks the
first unconsumed token after continuing a one-part operator.
Preserve the existing delimiter test. Also reject this short
attempt when all of the following hold.

- The current token also starts a multipart operator at the floor
  or below.
- The unconsumed part is outside the current hole's awaited delimiter.
- Every candidate for that part is a one-part infix above the floor.

This lets the enclosing operator parse the unrestricted inner hole.
It still has to consume the actual delimiter and the proof. Charge
candidate inspection to the same step budget. The [parser tests](../../lib/mixfix/mixfix_test.ml)
check both groupings, the awaited delimiter and a bounded 100-step
chain. The [source test](../../agda-oxide/semantics/elab/notations/operators_test.ml)
checks a computed result through an applied module and rejects
malformed steps.

As in [decision 0558](0558_skip_operator_forms_that_strand_an_atom.md),
ordered choice still does not enumerate all complete parses.
For example, `start 1 ≤ 2 ≤ 3 by 4` is ambiguous in Agda 2.8.0.
The second `≤` can itself start the multipart step, so the new
one-part test does not apply. Both builds accept this separate case.
See [the oracle and cost comparison](../bench/history/2026_12_14_infix_steps/README.md).

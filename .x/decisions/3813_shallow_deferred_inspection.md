# Inspect large arguments before unfolding shallow deferred calls

After a local solve, a deferred call can no longer reuse openings from
the start of the comparison. Its arguments can contain whole proof
trees. In the pinned `Categories.Diagram.End.Parameterized`, a replay-free
inspection of the ten arguments to `Terminal⇒End` took 131,545 steps in a
development trace. The 16,384-step probe stopped early, then ordinary
conversion unfolded the same proof in several fields.

Allow up to 262,144 steps before the next conversion boundary for a pair
of deferred copies at depths zero through three. Use the existing guards
on the callee, argument spines, scope and modes. Require at least eight
times this allowance in remaining fuel. Nested calls at greater depth
retain the short probe so each field cannot spend the larger allowance
again. All work still draws on the same checker fuel.

Only replay-free success can discharge the equation. A request to solve,
a mismatch or reaching the local cutoff returns to the original images.
The [model](3812_completed_inspection_allowance.md) covers extending an
already completed inspection. Check the actual evaluation path separately.

A new depth-15 argument test failed on the old implementation because
both results were forced. The new version leaves them deferred in all four
evaluators. A different last argument still forces both results and fails.
Depth 20 exercises fallback with equal and unequal images. The release
unification and rename suites pass 459 and 61 cases respectively.

The release now gets past 213:47 but exhausts the budget at 213:7.
Keep the file outside coverage. Can the second argument comparison be
completed without repeating the same conversions inside its proof?

See the [control measurements](../bench/history/2026_12_24_shallow_deferred_inspection/README.md).

## Narrower and deeper calls

The large allowance applied to calls of at least five arguments at depths zero
through three. In agda-unimath's `pisano-periods`, the costly calls have two or three
arguments, such as the composition of a successor with a pair of Fibonacci numbers,
and sit up to seven levels below the start of a comparison. Conversion unfolded the
same product on both sides in every field.

Two arguments and a depth below eight now suffice. The other conditions stay the
same: at most an eighth of the remaining fuel, no more than 8,388,608 steps, and only
a success without a replay discharges the equation. Fifteen other expensive modules
stop at the same place or pass as before.

See the [measurements](../bench/history/2026_12_25_pisano_periods/README.md).

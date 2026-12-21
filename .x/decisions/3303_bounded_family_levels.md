# Keep a bounded family level open for the body

Equality's Modality.Basics applies a family P to a type under a
modality. The signature of ◯Wη→W◯-Acc bounds its inherited level p
by the section level a. Turning p into a hidden parameter makes the
body compare Set p with Set a for arbitrary p.

Keep a held level open when an unguarded equation still has the form
p ⊔ a = a, in either order. Require the full outer context on p and
a bare section variable for a. Leave the original hole in its own
context when widening other holes. Its solution must be independent
of the generalized family. Written parameters remain rigid and the
original equation must still check.

Agda 2.8.0 with double checking and the updated checker accept the
reduced examples in generalized_constraints_test with the body fixing
p to a or zero. Both reject the identity body with no such evidence.
The package still needs work on the conversion budget. No new path
is recorded here.

See the [control measurements](../bench/history/2026_12_21_bounded_family_levels/README.md).

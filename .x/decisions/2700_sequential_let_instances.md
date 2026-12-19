# 2700. Register completed let instances in source order

A named let instance was registered only after checking its entire
block. In Numeric.Rational.Properties, the third binding therefore
could not find the second binding's proof of a nonzero factor.

Notify the instance block after checking each signed or inferred
value binding in a let. Register the candidate with its scope name
so a shadowing definition hides it. Mark that definition as registered
for the block's final pass. Keep the existing callback for anonymous
instances and the existing rules for module signatures.

Agda 2.8.0 and the checker accept both a signed and an inferred
prerequisite. Placing it after its use fails with no instance of A.
The [package replay](../bench/history/2026_12_19_prelude_complete/README.md)
covers the anonymous proofs in mulQ-sound as well.

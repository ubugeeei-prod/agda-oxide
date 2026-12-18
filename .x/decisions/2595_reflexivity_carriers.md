# Recognize the checked sort of a reflexivity witness

The private variable `r : ∀ a → R a a` in Cubical Mini's
Foundations.IdentitySystem.Strict leaves the domain unwritten.
Agda 2.8.0 infers it from the relation and emits no sort warning.
The warning check used to stop as soon as it saw an untyped binder.

Check the elaborated telescope for a binary relation with the same
carrier at both positions, a result in a named universe and a final
binder over that carrier. Require the relation to be applied to this
last variable twice. Check the carrier's binder at its original depth.
Only a single ordinary explicit binder with a three-name application
gets the new written form. An open result such as `∀ a → _` still
fails under warning errors, as confirmed with Agda.

The regression covers both inferred and written domains and the open
result. The 80 declaration cases and the mutual block and sealing
differential tests passed. Other unrecognized sorts remain undecided.

[Package coverage and controls](../bench/history/2026_12_19_reflexivity_carriers/README.md)

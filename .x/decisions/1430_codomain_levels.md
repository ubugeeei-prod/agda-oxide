# Recover function sorts with outer level variables

The sort of Nat → Set b supplies lsuc b even while b is an unsolved
metavariable created outside the function binder. Share the existing
binder-occurrence check between type recovery and function sort inference.
Delay recovery if the unresolved level mentions the binder. Ordinary
equations and the final unsolved goal check still apply.

Agda 2.8.0 and the four Ag2O modes agreed on direct, eta-expanded
and explicitly instantiated examples and five failing controls. The
metavariable tests cover incorrect universes and domains and a remaining
hole. See the [measurements and original sources](../bench/history/2026_12_15_codomain_levels/README.md).

# Compare a composition of types on the two ends of a path

Cubical f92da774 `Algebra/CommRing/Properties.agda` line 363 needs
`transportRefl (cong fst p)` to start at `cong fst (transport refl p)`.
Applying both paths at a fresh coordinate gives two compositions in a
universe. One side projects a partial union of pairs. The other selects
between the first projections. Off the boundary neither branch of that
union need reduce.

Use the existing face comparison for two universe carriers when both
extents are the boundary of the same rigid coordinate in scope. Recognize
either order of the coordinate and its complement. This is the restricted
case of Agda's `compareTermOnFace` modeled in
[the system specification](../../agda-oxide/semantics/core/unify/unify_projected_systems.agda).
The two endpoint assignments do not cover a generic interval point.
Still compare levels, carriers, extents and bases. Preserve the fallback
for flexible sides, blocked formulas and other universe faces. In
particular, avoid distributing arbitrary formulas to try this rule.

The [regression](../../agda-oxide/semantics/elab/driver/elab_kan_primitives_test.ml)
failed before the change. Agda 2.8.0 and all four evaluator modes accept
the reduced pair and reject separate changes to the low and high walls.
On the standalone pair file, all modes pass at 722 steps and exhaust the
budget at 721. The original module checks 246 definitions in every
evaluator mode at the default budget. See the [paired runs](../bench/history/2026_12_16_universe_walls/README.md).

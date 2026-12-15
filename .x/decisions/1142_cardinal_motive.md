# Infer the motive universe of a cardinal product

In Cubical.Data.Cardinal.Properties the left zero in AnnihilL
introduces an implicit level depending on the argument of the
eliminator. The motive has one fixed universe. Its level constraint
is `?c a = lsuc a ⊔ lsuc (?b a t)`. At a point, the unknown receives
a constructor instead of the variable t. The two inequalities there
cannot be inverted directly.

Extend [relation path pruning](0918_relation_path_levels.md) to
two successor levels with one rigid outer variable. Require distinct
metas and full contexts differing by precisely the newest variable.
Generalization can change the position of this argument. Deleting
it must recover the entire ordered outer telescope. Drop only that
dependency. The join by itself cannot determine the remaining level.

The reduced [MotiveLevels proof](../../agda-oxide/semantics/core/unify/unify.agda)
checks the inferred value at a constructor by reflexivity. On this
example Agda 2.8.0 with `--safe --double-check -v tc.meta:15` removes
the Box argument before assigning the level. The
[controls](../../agda-oxide/semantics/elab/constraints/metas_test.ml) accept
either order of the two bounds, leave either bound alone unresolved,
and reject a contradictory successor. General maxima remain outside
this rule.

See the [original sources and comparison](../bench/history/2026_12_14_cardinal/README.md).

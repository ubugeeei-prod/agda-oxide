# 2286. Check successive natural splits at both path endpoints

[Group.Base line 169](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/Group/Base.agda#L169)
defines the second projection of a path by cases on zero, one and
successors of successors. Comparing at a single generic successor
leaves the projection stuck on the second split.

Follow complete splits on the predecessor of the same natural, accounting
for the optional binding of the reconstructed scrutinee. Stop at another
slot, an indexed refinement or an incomplete split. For depth k, compare
all k concrete cases and the entire remaining family at k successors of a
fresh variable. Refresh the field and the target inside each refinement.
Keep the inner interval fresh and inspect both outer endpoints. The walk
uses the existing depth and step budgets. An earlier private cutoff at 32
rejected a valid 33-level example.

The colocated Agda proof shows that these cases cover the naturals.
The executable test separately checks both directions and corrupts
one branch at a time. Agda 2.8.0 and all four evaluator modes agreed
on two valid dependent controls, six invalid variants and valid split
depths 1, 2, 3, 8, 32, 33 and 64. They also accepted the
[ten-definition reduction](../bench/history/2026_12_16_successor_fields/README.md).
The original module still fails at line 205 on an inferred pattern
domain. Can the checker infer the local lemma's domain before splitting?

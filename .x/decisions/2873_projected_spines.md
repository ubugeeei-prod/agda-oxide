# 2873. Check the whole spine before pruning neutral arguments

Neutral pruning builds a list of arguments to keep. A projection in
the hole's spine always prevents building that list, even after two
or more applications. A raw constructor argument cannot be neutral
with rewriting off either. Check these cases before reading back the
candidate solution. Charge a step for each skipped application and
keep the old traversal during operand capture or rewriting.

This test concerns the eliminations of the hole. A projection within
an argument still needs the ordinary scope check. Failure to prune
leaves the original equation for the solver. The remaining cost of
looking for pending metas in solved records needs separate work. See the
[measurements](../bench/history/2026_12_20_projected_spines/README.md).

# 2994. Inspect inferred families at the input to a composition

In dependent composition the solved family can mention the recursive
map. Checking that family on an arbitrary value loses the evidence
that the checked result uses the child. Recognize the inline body
`λ x → g (f x)` and result `Z (f x)` together. Visit the small inferred
lambda applied to the same rigid variable under a fresh argument.
Keep the ordinary call traversal and decrease check for this visit.
Limit the rule to a solved meta applied to variables in ordinary
unguarded groups outside path checking. Retain checks for every
other unused argument.

The adjacent example checks rebuilding at the child. Tests reject
a loop in the input or the map, disabled inlining and insufficient
fuel. Explicit motives remain outside this case. Can the same
reasoning be justified for an explicitly supplied family? See the
[measurements](../bench/history/2026_12_21_composition_family/README.md).

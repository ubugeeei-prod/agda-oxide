# 3092. Retain a checked global name in reflection

A tactic inspecting the head of its checked bundle needs its name
before normalisation. Perform the ordinary type and term checks first.
For a completed definition with no arguments or module parameters,
quote the checked syntax in the ordinary context. Keep value quotation
for normalisation, restricted reduction, reordered variables, active
rewrites and unsuccessful syntax readback.

The Ring solver in standard-library-meta also asks for the checked
definition's clauses. Can we expose a closed clause without evaluating
its body first? See the
[measurements](../bench/history/2026_12_21_checked_reflection_names/README.md).

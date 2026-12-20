# 3094. Check sections before pointwise equality proofs

In a nested application under congruence, the section can determine
the indices needed inside a pointwise proof. Check the map before
descending into that proof. Use the target only for an independent
result, retaining the existing occurrence check for a dependent
wrapper. Leave the final application and every operand subject to
ordinary checking.

Can we narrow the trigger further on already successful applications?
A missing witness for the entire inner application still leaves two
reduced examples unresolved. See the
[measurements](../bench/history/2026_12_21_indexed_algebra_sections/README.md).

# 3297. Infer a copied pair tail under a later proof split

After matching two equalities, an index copied from earlier parameters
does not need another slot. Extend the last-binder case only if the
immediately following split tuple accounts for every newer bound
variable exactly once in order, around a pair of equal nullary
constructors. Keep the full argument on any discrepancy. Limit the
scan to 24 slots and four leading fields, charging each step.

Can an unrelated later binder be distinguished safely from a field
of a different split? See the
[measurements](../bench/history/2026_12_21_split_proof_suffix/README.md).

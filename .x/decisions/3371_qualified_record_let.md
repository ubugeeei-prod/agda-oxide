# 3371. Check qualified record constructors in let patterns

A qualified constructor applied to patterns in a let can bind
fields of an inferred record. Resolve the name before grouping
ordinary clauses and send recognized constructors through the
record pattern checker. This preserves checks for an eta record,
matching fields and an inferred right hand side. Keep ordinary
function heads and where declarations on the original path.

What determines the receiver type of the later postfix
projection in Definition.Typed.Decidable.Internal? See the
[measurements](../bench/history/2026_12_21_qualified_record_let/README.md).

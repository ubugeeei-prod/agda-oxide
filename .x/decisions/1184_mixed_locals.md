# 1184. Scope a local where block to one mixed projection

The agda-unimath well-ordering principle for finite types defines
three projections of one result by copatterns and another branch by
ordinary clauses with a split. A nested projection names a recursive
call in a local `where` block. Grouping projections into an extended
lambda used to reject that clause.

[Mixed branch grouping](../../agda-oxide/semantics/elab/clauses/copatterns.ml)
carries each anonymous local block on its own synthesized lambda clause.
Clear the block on the grouped clause so the first field cannot expose
its helpers to siblings.
[Extended lambda elaboration](../../agda-oxide/semantics/elab/declarations/declarations.ml)
restores the block on the projection before ordinary clause elaboration.
This reuses the existing binder, duplicate name, local declaration and
termination checks. A let expression would permit different shadowing.
Source lambdas, face systems and reflected lambdas start without local
blocks. A do alternative that repacks patterns preserves the clause.

Only anonymous local blocks on projections with a right-hand side are
admitted here. A named module, a rewrite or a with split on the
projection itself still requires separate handling. An omitted hidden
pattern cannot acquire a sibling's binder when it carries a local
block. The existing absence check only accounts for the left- and
right-hand sides, so the merge would risk capturing names in the
declarations. This conservative restriction may refuse a valid merge
until a scope-aware absence check can include those declarations.

[Regression tests](../../agda-oxide/semantics/elab/clauses/copatterns_test.ml)
check reduction and reject incorrect results, name leakage, shadowing,
ill-typed helpers and non-decreasing calls. See the
[measurements and oracle comparison](../bench/history/2026_12_14_mixed_locals/README.md).

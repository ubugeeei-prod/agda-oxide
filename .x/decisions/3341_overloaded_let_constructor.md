# 3341. Infer a bare constructor from uses of a local binding

An untyped local binding can introduce an overloaded constructor
with no written arguments. When constructor inference is
deferred under local shadowing, give the existing postponed
constructor check a chance to use the binding's inferred type.
An unresolved or inconsistent choice must still fail.

Can a later argument similarly determine the type of a
callback inside an inferred local binding? See the
[measurements](../bench/history/2026_12_21_overloaded_let_constructor/README.md).

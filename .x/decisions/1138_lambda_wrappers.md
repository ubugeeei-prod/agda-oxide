# Share a quotation across rebuilt lambda wrappers

Opening a shared term in GroupPath can reconstruct a lambda many
times around the same code and environment. In the bounded recent
quotation table, allow a hit at the same level when binder, body
and environment all have physical identity. No captured value is
forced or compared structurally. The table still belongs to one
quotation and a hash collision alone cannot cause a hit.

The [tests](../../agda-oxide/semantics/core/eval/eval_test.ml) check sharing
against ordinary quotation, force bucket collisions with each part
changed, and put an escaping variable or the solution's own meta in
the second environment. Both solutions must fail.

The [GroupPath prefix](../bench/history/2026_12_14_function_lines/README.md)
uses fewer instructions and less peak memory. The complete module
still exhausts the default budget.

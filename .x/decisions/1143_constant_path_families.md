# Skip unused path applications in constant families

In the smash product, `cong fst` specializes a dependent path family
`λ i → B (p i)` to a constant codomain. Computing the checked argument
`p i` before applying B can reconstruct a large transport even though
the codomain ignores it.

Only consider a variable applied to a saturated path application.
Resolve a flexible head as ordinary application does. For a lambda,
scan at most 64 nodes with the existing slot mask, starting at depth
zero to include the argument itself. A set bit or an inconclusive
walk evaluates the argument. An unused binding gets the erased value
to preserve the indices of the remaining environment. Retained calls
still receive the original argument. Keep the ordinary evaluation
order under operand capture or rewriting.

The [four-mode tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
exercise a solved and an open meta, a use under a binder, operand
capture and a retained call. [Measurements](../bench/history/2026_12_14_constant_path/README.md)
include a repeated path, the unchanged prefix and the next unsupported
constructor. Further path arguments and general applications remain eager.

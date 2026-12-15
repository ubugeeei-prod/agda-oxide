# Check a written lambda after inferring its first hidden domain

[The point inclusion of an isolated element](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/foundation/isolated-elements.lagda.md#L349)
uses `λ p → refl` as a proof of injectivity. Its expected type has
the shape `{x y : A} → f x ≡ f y → x ≡ y`. At the first visit to the
lambda, the operand type for `p` already has a known equality head.
The domain of `x` and `y` is still a metavariable. Comparing the two
variables immediately rejects the proof. Comparing the result of the
enclosing application first determines `A` as the empty eta record
`unit`, so its two elements agree by ordinary conversion.

In [Heads.check_application](../../agda-oxide/semantics/elab/expressions/heads.ml)
let a written lambda wait when the first binder of its expected
function type is implicit and its domain forces to a flexible head.
Use the existing operand plan for independent arguments. The check
stays inside the application and the term keeps its original argument
order. Dependent operands, instance insertion and conversion keep
their existing rules. No equality, termination or metavariable check
is skipped.

The [regression](../../agda-oxide/semantics/elab/expressions/heads_test.ml) checks
the inferred and explicitly written hidden binders and a reflexivity
proof about the result. It rejects a natural number domain, disabled
eta, the wrong proof and an open hole. The [comparisons](../bench/history/2026_12_14_hidden_domains/README.md)
also exercise a single-constructor datatype, a record containing a
natural number and an abstract carrier. A hidden domain deeper in the
telescope without a flexible leading domain remains outside this rule.

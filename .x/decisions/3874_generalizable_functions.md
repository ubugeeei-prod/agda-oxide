# Check an applied generalizable variable after its type is known

`Container/List` in Equality declares

```agda
∷≈ : _≈-bag_ {C₂ = List} (lkup (inj₁ tt) ∷ (n , lkup ∘ inj₂)) (suc n , lkup)
```

for generalizable `lkup : A` and `A : Type a`. The type of `lkup` starts as a
metavariable. Its first use applies it, and the checker invented a function type
`(x : ?D) → ?C x` for it. The element type of the list became `?C (inj₁ tt)`. The later
uses then asked for `?C x = ?C (inj₁ tt)`, which has no solution for a variable `x`.

Agda postpones the arguments of a head whose type is a metavariable. The composition
`lkup ∘ inj₂` gives `lkup` an ordinary function type, and the first use follows from it.
`waits_for_variable_type` in
[`expression_waiting.ml`](../../agda-oxide/semantics/elab/expressions/expression_waiting.ml)
postpones an application of a generalizable variable in the same way, with the queue
that already holds sections and lambdas. When nothing else fixes the type, the forced
retry checks the application as before.

A generalizable variable becomes a hidden argument at its first use, so waiting must not
change their order. `Modality/Basics` in Equality binds `{s} {x} {f}` for the premise
`s (η x) (η (f x)) ≡ f x`. Agda makes all variables first, in the order of the source.
Before an application waits, `generalized_tree` in
[`generalized_names.ml`](../../agda-oxide/semantics/elab/constraints/generalized_names.ml)
makes the variables it mentions in that order. An infix operator comes after its first
operand.

Only generalizable variables wait. A variable bound by a lambda has a domain that an
enclosing application often settles itself, and its rules are older and separate.

Agda 2.8.0 and Ag2O agree on 14 small modules. They accept a use before or after the
plain variable and reject a wrong index. Both reject a signature that never fixes the
function type, and a clause that names the hidden arguments in another order.

[Measurements](../bench/history/2026_12_26_erasure_names/README.md).

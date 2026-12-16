# Preserve explicit unrestricted quantities on grouped binders

The local motive in equality's `Bijection.agda:286` starts with
`λ {@ω p₁ p₂ : Σ A B} (@ω _ : p₁ ≡ p₂) → …`. Agda accepts both
`@ω` and `@plenty` for an unrestricted binder, including under
`--no-erasure`. The names follow Agda's `Syntax/Concrete/Attribute.hs`.
Explicit unrestricted quantity and omission have different checking
rules. A lambda can omit the quantity when the expected function erases
its argument. Writing `@ω` in that position raises `WrongQuantityInLambda`,
even when the body ignores the argument.

Parse quantities once and retain both token references. Only zero
quantity contributes to the file's first erasure. Preserve all three
states through lambda expansion and check a written quantity when the
corresponding binder is matched. Inferred lambda and Pi types and module
telescopes erase only zero quantities. The existing relevance and tactic
checks still apply. Mark plain lambda parameters for the same warning
checks as plain Pi parameters. Conflicting annotations are rejected
during parsing.

This change covers grouped binders. Declarations, arrows and extended
lambda attributes continue to use their own grammar. The local proof
computes an application with two hidden unrestricted parameters and a
visible unrestricted placeholder. It does not model all quantity rules.

[Verification and costs](../bench/history/2026_12_16_unrestricted_binder_quantities/README.md)
